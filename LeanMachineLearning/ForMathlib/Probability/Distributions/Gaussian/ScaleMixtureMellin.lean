/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic

/-!
# The radial density of a Gaussian scale mixture as a Mellin--Barnes integral

For an almost everywhere positive variance `V`, the density of `√V g`, with `g` a standard Gaussian
vector in dimension `2 c`, is at the point `y` the function
`u ↦ ∫ (2 π V) ^ (-c) * exp (-u / (2 V))` of `u = ‖y‖²`. Its Mellin transform is
`π ^ (-c) 2 ^ (s - c) Γ(s) E[V ^ (s - c)]`, and Mellin inversion expresses the density through the
moments of `V` alone. No source states this at this generality; for a product of chi-squared
variances it is the Meijer `G`-function representation of the prior of a deep linear network.

## Main results

* `ProbabilityTheory.mellin_scaleMixtureRadialDensity`
* `ProbabilityTheory.scaleMixtureRadialDensity_eq_mellinInv`
* `ProbabilityTheory.integral_exp_neg_mul_eq_mellinInv`: the characteristic function.
-/

public section

open MeasureTheory Set Complex
open scoped Real

namespace ProbabilityTheory

/-- `x ^ c * exp (-x)` is bounded by `c ^ c` on the positive half line. -/
private lemma rpow_mul_exp_neg_le {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) :
    x ^ c * Real.exp (-x) ≤ c ^ c := by
  rcases eq_or_lt_of_le hc with rfl | hc'
  · simpa using hx
  have h : x / c ≤ Real.exp (x / c - 1) := by
    simpa using Real.add_one_le_exp (x / c - 1)
  have h' := Real.rpow_le_rpow (div_nonneg hx hc) h hc
  rw [Real.div_rpow hx hc, ← Real.exp_mul, show (x / c - 1) * c = x - c by field_simp,
    div_le_iff₀ (Real.rpow_pos_of_pos hc' _)] at h'
  calc x ^ c * Real.exp (-x) ≤ Real.exp (x - c) * c ^ c * Real.exp (-x) := by gcongr
    _ = c ^ c * Real.exp (-c) := by
        rw [mul_right_comm, ← Real.exp_add, mul_comm]
        ring_nf
    _ ≤ c ^ c := mul_le_of_le_one_right (Real.rpow_nonneg hc _) (by simpa using hc)

/-- The Gaussian kernel of variance `v` in dimension `2 c` is bounded away from the origin. -/
private lemma gaussianKernel_le {v u c : ℝ} (hv : 0 < v) (hu : 0 < u) (hc : 0 ≤ c) :
    (2 * π * v) ^ (-c) * Real.exp (-u / (2 * v)) ≤ (π * u) ^ (-c) * c ^ c := by
  have h := rpow_mul_exp_neg_le (x := u / (2 * v)) (by positivity) hc
  have e : (2 * π * v) ^ (-c) = (π * u) ^ (-c) * (u / (2 * v)) ^ c := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      Real.div_rpow hu.le (by positivity), show 2 * π * v = π * (2 * v) by ring,
      Real.mul_rpow Real.pi_pos.le (by positivity), Real.mul_rpow Real.pi_pos.le hu.le]
    have := (Real.rpow_pos_of_pos hu c).ne'
    field_simp
  rw [e, mul_assoc, neg_div]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The Mellin transform of the Gaussian kernel of variance `v`. -/
private lemma integral_cpow_mul_gaussianKernel {v c : ℝ} (hv : 0 < v) {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * (((2 * π * v) ^ (-c) * Real.exp (-u / (2 * v)) : ℝ) : ℂ)
      = (π : ℂ) ^ (-(c : ℂ)) * (2 : ℂ) ^ (s - c) * Gamma s * (v : ℂ) ^ (s - c) := by
  have h := integral_cpow_mul_exp_neg_mul_Ioi hs (r := (2 * v)⁻¹) (by positivity)
  have e : ∀ u : ℝ, (u : ℂ) ^ (s - 1) * (((2 * π * v) ^ (-c) * Real.exp (-u / (2 * v)) : ℝ) : ℂ)
      = (((2 * π * v) ^ (-c) : ℝ) : ℂ)
        * ((u : ℂ) ^ (s - 1) * cexp (-(((2 * v)⁻¹ : ℝ) * u))) := fun u => by
    rw [show -u / (2 * v) = -((2 * v)⁻¹ * u) by ring]
    push_cast
    ring
  simp_rw [e]
  rw [integral_const_mul, h]
  have h2v : (1 / (((2 * v)⁻¹ : ℝ) : ℂ)) = ((2 * v : ℝ) : ℂ) := by
    push_cast
    rw [one_div, inv_inv]
  have key : (((2 * π * v) ^ (-c) : ℝ) : ℂ) * ((2 * v : ℝ) : ℂ) ^ s
      = (π : ℂ) ^ (-(c : ℂ)) * (2 : ℂ) ^ (s - c) * (v : ℂ) ^ (s - c) := by
    rw [ofReal_cpow (by positivity), show 2 * π * v = π * (2 * v) by ring, ofReal_mul,
      ofReal_mul_cpow Real.pi_pos.le, mul_assoc, ofReal_neg,
      ← cpow_add _ _ (by exact_mod_cast (by positivity : (2 * v : ℝ) ≠ 0)),
      show -(c : ℂ) + s = s - c by ring, ofReal_mul 2 v,
      ofReal_mul_cpow (by norm_num), ofReal_ofNat, mul_assoc]
  rw [h2v, ← mul_assoc, key]
  ring

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {V : α → ℝ} {c σ : ℝ}

/-- The radial density of a scale mixture is an absolutely convergent integral away from the
origin. -/
lemma integrable_scaleMixtureKernel (hV : Measurable V) (hpos : ∀ᵐ a ∂μ, 0 < V a) (hc : 0 ≤ c)
    {u : ℝ} (hu : 0 < u) :
    Integrable (fun a => (2 * π * V a) ^ (-c) * Real.exp (-u / (2 * V a))) μ := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
    ((π * u) ^ (-c) * c ^ c) (hpos.mono fun a ha => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact gaussianKernel_le ha hu hc

/-- The joint integrability that exchanges the Mellin integral with the mixture. -/
private lemma integrable_cpow_mul_gaussianKernel (hV : Measurable V) (hpos : ∀ᵐ a ∂μ, 0 < V a)
    {s : ℂ} (hs : 0 < s.re) (hint : Integrable (fun a => V a ^ (s.re - c)) μ) :
    Integrable (Function.uncurry fun (u : ℝ) a => (u : ℂ) ^ (s - 1)
        * (((2 * π * V a) ^ (-c) * Real.exp (-u / (2 * V a)) : ℝ) : ℂ))
      ((volume.restrict (Ioi 0)).prod μ) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (u : ℝ) a => (u : ℂ) ^ (s - 1)
      * (((2 * π * V a) ^ (-c) * Real.exp (-u / (2 * V a)) : ℝ) : ℂ))
      ((volume.restrict (Ioi 0)).prod μ) :=
    Measurable.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)
  refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
  all_goals
    have hnorm : ∀ a, 0 < V a → ∀ u ∈ Ioi (0 : ℝ), ‖(u : ℂ) ^ (s - 1)
        * (((2 * π * V a) ^ (-c) * Real.exp (-u / (2 * V a)) : ℝ) : ℂ)‖
        = (2 * π * V a) ^ (-c) * (u ^ (s.re - 1) * Real.exp (-((2 * V a)⁻¹ * u))) := by
      intro a ha u hu
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu, norm_real,
        Real.norm_of_nonneg (by positivity), sub_re, one_re, neg_div, div_eq_inv_mul]
      ring
  · filter_upwards [hpos] with a ha
    have h : IntegrableOn (fun u => (2 * π * V a) ^ (-c)
        * (u ^ (s.re - 1) * Real.exp (-((2 * V a)⁻¹ * u)))) (Ioi 0) := by
      refine Integrable.const_mul ?_ _
      have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := s.re - 1) (p := 1) (b := (2 * V a)⁻¹)
        (by linarith) one_pos (by positivity)
      refine IntegrableOn.congr_fun this (fun u _ => ?_) measurableSet_Ioi
      simp only [Real.rpow_one, neg_mul]
    refine h.mono' (Measurable.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)) ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono fun u hu => (hnorm a ha u hu).le
  · refine (hint.const_mul (π ^ (-c) * 2 ^ (s.re - c) * Real.Gamma s.re)).congr ?_
    filter_upwards [hpos] with a ha
    simp only [Function.uncurry]
    rw [setIntegral_congr_fun measurableSet_Ioi (hnorm a ha), integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hs (by positivity), one_div, inv_inv,
      show 2 * π * V a = π * (2 * V a) by ring, Real.mul_rpow Real.pi_pos.le (by positivity),
      show π ^ (-c) * 2 ^ (s.re - c) * Real.Gamma s.re * V a ^ (s.re - c)
        = π ^ (-c) * (2 * V a) ^ (s.re - c) * Real.Gamma s.re by
          rw [Real.mul_rpow two_pos.le ha.le]; ring,
      sub_eq_neg_add s.re c, Real.rpow_add (by positivity : (0 : ℝ) < 2 * V a)]
    ring

/-- **The Mellin transform of the radial density of a Gaussian scale mixture.** -/
theorem mellin_scaleMixtureRadialDensity (hV : Measurable V) (hpos : ∀ᵐ a ∂μ, 0 < V a) {s : ℂ}
    (hs : 0 < s.re) (hint : Integrable (fun a => V a ^ (s.re - c)) μ) :
    mellin (fun u => ((∫ a, (2 * π * V a) ^ (-c) * Real.exp (-u / (2 * V a)) ∂μ : ℝ) : ℂ)) s
      = (π : ℂ) ^ (-(c : ℂ)) * (2 : ℂ) ^ (s - c) * Gamma s * ∫ a, (V a : ℂ) ^ (s - c) ∂μ := by
  unfold mellin
  simp_rw [smul_eq_mul, ← integral_complex_ofReal, ← integral_const_mul]
  rw [integral_integral_swap (integrable_cpow_mul_gaussianKernel hV hpos hs hint),
    integral_const_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (hpos.mono fun a ha => ?_)
  exact integral_cpow_mul_gaussianKernel ha hs

/-- The radial density of a scale mixture is continuous away from the origin. -/
private lemma continuousAt_scaleMixtureRadialDensity (hV : Measurable V)
    (hpos : ∀ᵐ a ∂μ, 0 < V a) (hc : 0 ≤ c) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (fun u => ∫ a, (2 * π * V a) ^ (-c) * Real.exp (-u / (2 * V a)) ∂μ) u := by
  refine continuousAt_of_dominated (bound := fun _ => (π * (u / 2)) ^ (-c) * c ^ c)
    (.of_forall fun x => Measurable.aestronglyMeasurable (by fun_prop)) ?_
    (integrable_const _) (.of_forall fun a => by fun_prop)
  filter_upwards [Ioi_mem_nhds (show u / 2 < u by linarith)] with x hx
  filter_upwards [hpos] with a ha
  rw [Real.norm_of_nonneg (by positivity)]
  refine le_trans ?_ (gaussianKernel_le ha (half_pos hu) hc)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
    exact div_le_div_of_nonneg_right (neg_le_neg (le_of_lt hx)) (by positivity)))
    (by positivity)

/-- **The radial density of a Gaussian scale mixture as a Mellin--Barnes integral** of the moments
of the variance. -/
theorem scaleMixtureRadialDensity_eq_mellinInv (hV : Measurable V) (hpos : ∀ᵐ a ∂μ, 0 < V a)
    (hc : 0 ≤ c) (hσ : 0 < σ) (hint : Integrable (fun a => V a ^ (σ - c)) μ) {u : ℝ}
    (hu : 0 < u) :
    ((∫ a, (2 * π * V a) ^ (-c) * Real.exp (-u / (2 * V a)) ∂μ : ℝ) : ℂ)
      = mellinInv σ (fun s => (π : ℂ) ^ (-(c : ℂ)) * (2 : ℂ) ^ (s - c) * Gamma s
          * ∫ a, (V a : ℂ) ^ (s - c) ∂μ) u := by
  set f : ℝ → ℂ := fun u =>
    ((∫ a, (2 * π * V a) ^ (-c) * Real.exp (-u / (2 * V a)) ∂μ : ℝ) : ℂ) with hf
  have hre : ∀ t : ℝ, ((σ : ℂ) + t * I).re = σ := fun t => by simp
  have hmellin : ∀ t : ℝ, mellin f (σ + t * I) = (π : ℂ) ^ (-(c : ℂ))
      * (2 : ℂ) ^ ((σ : ℂ) + t * I - c) * Gamma (σ + t * I)
      * ∫ a, (V a : ℂ) ^ ((σ : ℂ) + t * I - c) ∂μ := fun t =>
    mellin_scaleMixtureRadialDensity hV hpos (by rw [hre]; exact hσ) (by rwa [hre])
  have hconv : MellinConvergent f σ := by
    have h := (integrable_cpow_mul_gaussianKernel (c := c) hV hpos (s := (σ : ℂ))
      (by simpa using hσ) (by simpa using hint)).integral_prod_left
    refine h.congr (.of_forall fun x => ?_)
    simp only [Function.uncurry, smul_eq_mul, hf]
    rw [integral_const_mul, integral_complex_ofReal]
  have hvert : VerticalIntegrable (mellin f) σ := by
    set g : ℂ → ℂ := fun s => (π : ℂ) ^ (-(c : ℂ)) * (2 : ℂ) ^ (s - c)
      * ∫ a, (V a : ℂ) ^ (s - c) ∂μ with hg
    have hgm : StronglyMeasurable fun t : ℝ => g (σ + t * I) := by
      simp only [hg]
      refine StronglyMeasurable.mul (Measurable.stronglyMeasurable (by fun_prop)) ?_
      exact StronglyMeasurable.integral_prod_right (f := fun (t : ℝ) a =>
        (V a : ℂ) ^ ((σ : ℂ) + t * I - c))
        (Measurable.stronglyMeasurable (by unfold Function.uncurry; fun_prop))
    have h := verticalIntegrable_Gamma_smul_of_norm_le (g := g) (σ := σ)
      (C := π ^ (-c) * 2 ^ (σ - c) * ∫ a, V a ^ (σ - c) ∂μ) (m := 0)
      (fun n => (lt_of_le_of_lt (neg_nonpos.2 n.cast_nonneg) hσ).ne') hgm.aestronglyMeasurable
      (.of_forall fun t => ?_)
    · refine h.congr (.of_forall fun t => ?_)
      simp only [hmellin, hg, smul_eq_mul]
      ring
    have h2 : ‖(2 : ℂ) ^ ((σ : ℂ) + t * I - c)‖ = 2 ^ (σ - c) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos two_pos]
      simp
    have hπ : ‖(π : ℂ) ^ (-(c : ℂ))‖ = π ^ (-c) := by
      rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      simp
    have hI : ‖∫ a, (V a : ℂ) ^ ((σ : ℂ) + t * I - c) ∂μ‖ ≤ ∫ a, V a ^ (σ - c) ∂μ := by
      refine norm_integral_le_of_norm_le hint (hpos.mono fun a ha => ?_)
      rw [norm_cpow_eq_rpow_re_of_pos ha]
      simp
    rw [pow_zero, mul_one]
    simp only [hg, norm_mul, h2, hπ]
    exact mul_le_mul_of_nonneg_left hI (by positivity)
  have hcont : ContinuousAt f u :=
    continuous_ofReal.continuousAt.comp (continuousAt_scaleMixtureRadialDensity hV hpos hc hu)
  rw [show ((∫ a, (2 * π * V a) ^ (-c) * Real.exp (-u / (2 * V a)) ∂μ : ℝ) : ℂ) = f u from rfl,
    ← mellinInv_mellin_eq σ f hu hconv hvert hcont]
  unfold mellinInv
  simp_rw [hmellin]

/-- The joint integrability for the Mellin transform of the Laplace transform of `V`. -/
private lemma integrable_cpow_mul_exp_neg (hV : Measurable V) (hpos : ∀ᵐ a ∂μ, 0 < V a)
    (hσ : 0 < σ) (hint : Integrable (fun a => V a ^ (-σ)) μ) {s : ℂ} (hs : s.re = σ) :
    Integrable (Function.uncurry fun (u : ℝ) a => (u : ℂ) ^ (s - 1)
        * ((Real.exp (-(u * V a) / 2) : ℝ) : ℂ)) ((volume.restrict (Ioi 0)).prod μ) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (u : ℝ) a => (u : ℂ) ^ (s - 1)
      * ((Real.exp (-(u * V a) / 2) : ℝ) : ℂ)) ((volume.restrict (Ioi 0)).prod μ) :=
    Measurable.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)
  refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
  all_goals
    have hnorm : ∀ a, ∀ u ∈ Ioi (0 : ℝ), ‖(u : ℂ) ^ (s - 1)
        * ((Real.exp (-(u * V a) / 2) : ℝ) : ℂ)‖
        = u ^ (σ - 1) * Real.exp (-((V a / 2) * u)) := by
      intro a u hu
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu, norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, sub_re, one_re, hs]
      ring_nf
  · filter_upwards [hpos] with a ha
    have h : IntegrableOn (fun u => u ^ (σ - 1) * Real.exp (-((V a / 2) * u))) (Ioi 0) := by
      have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := σ - 1) (p := 1) (b := V a / 2)
        (by linarith) one_pos (by positivity)
      refine IntegrableOn.congr_fun this (fun u _ => ?_) measurableSet_Ioi
      simp only [Real.rpow_one, neg_mul]
    refine h.mono' (Measurable.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)) ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono fun u hu => (hnorm a u hu).le
  · refine (hint.const_mul (2 ^ σ * Real.Gamma σ)).congr ?_
    filter_upwards [hpos] with a ha
    simp only [Function.uncurry]
    rw [setIntegral_congr_fun measurableSet_Ioi (hnorm a),
      Real.integral_rpow_mul_exp_neg_mul_Ioi hσ (by positivity), one_div, inv_div,
      Real.div_rpow two_pos.le ha.le, Real.rpow_neg ha.le]
    ring

/-- **The Mellin transform of the Laplace transform** `u ↦ E exp (-u V / 2)` of a variance. -/
theorem mellin_integral_exp_neg_mul (hV : Measurable V) (hpos : ∀ᵐ a ∂μ, 0 < V a)
    (hσ : 0 < σ) (hint : Integrable (fun a => V a ^ (-σ)) μ) {s : ℂ} (hs : s.re = σ) :
    mellin (fun u => ((∫ a, Real.exp (-(u * V a) / 2) ∂μ : ℝ) : ℂ)) s
      = (2 : ℂ) ^ s * Gamma s * ∫ a, (V a : ℂ) ^ (-s) ∂μ := by
  unfold mellin
  simp_rw [smul_eq_mul, ← integral_complex_ofReal, ← integral_const_mul]
  rw [integral_integral_swap (integrable_cpow_mul_exp_neg hV hpos hσ hint hs),
    integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (hpos.mono fun a ha => ?_)
  have h := integral_cpow_mul_exp_neg_mul_Ioi (a := s) (by rw [hs]; exact hσ)
    (r := V a / 2) (by positivity)
  have e : ∀ u : ℝ, (u : ℂ) ^ (s - 1) * ((Real.exp (-(u * V a) / 2) : ℝ) : ℂ)
      = (u : ℂ) ^ (s - 1) * cexp (-(((V a / 2 : ℝ)) * u)) := fun u => by
    rw [show -(u * V a) / 2 = -((V a / 2) * u) by ring]
    push_cast
    ring
  dsimp only
  simp_rw [e]
  have harg : (V a : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg ha.le]
    exact Real.pi_ne_zero.symm
  have h2 : (1 / ((V a / 2 : ℝ) : ℂ)) = ((2 : ℝ) : ℂ) * (((V a)⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [h, h2, ofReal_mul_cpow two_pos.le, ofReal_inv, inv_cpow _ _ harg, ← cpow_neg, ofReal_ofNat]
  ring

/-- **The Laplace transform of a variance as a Mellin--Barnes integral** of its negative moments;
`E exp (-‖t‖² V / 2)` is the characteristic function of the scale mixture `√V g`. -/
theorem integral_exp_neg_mul_eq_mellinInv (hV : Measurable V) (hpos : ∀ᵐ a ∂μ, 0 < V a)
    (hσ : 0 < σ) (hint : Integrable (fun a => V a ^ (-σ)) μ) {u : ℝ} (hu : 0 < u) :
    ((∫ a, Real.exp (-(u * V a) / 2) ∂μ : ℝ) : ℂ)
      = mellinInv σ (fun s => (2 : ℂ) ^ s * Gamma s * ∫ a, (V a : ℂ) ^ (-s) ∂μ) u := by
  set f : ℝ → ℂ := fun u => ((∫ a, Real.exp (-(u * V a) / 2) ∂μ : ℝ) : ℂ) with hf
  have hre : ∀ t : ℝ, ((σ : ℂ) + t * I).re = σ := fun t => by simp
  have hmellin : ∀ t : ℝ, mellin f (σ + t * I) = (2 : ℂ) ^ ((σ : ℂ) + t * I)
      * Gamma (σ + t * I) * ∫ a, (V a : ℂ) ^ (-((σ : ℂ) + t * I)) ∂μ := fun t =>
    mellin_integral_exp_neg_mul hV hpos hσ hint (hre t)
  have hconv : MellinConvergent f σ := by
    have h := (integrable_cpow_mul_exp_neg hV hpos hσ hint (s := (σ : ℂ))
      (by simp)).integral_prod_left
    refine h.congr (.of_forall fun x => ?_)
    simp only [Function.uncurry, smul_eq_mul, hf]
    rw [integral_const_mul, integral_complex_ofReal]
  have hvert : VerticalIntegrable (mellin f) σ := by
    set g : ℂ → ℂ := fun s => (2 : ℂ) ^ s * ∫ a, (V a : ℂ) ^ (-s) ∂μ with hg
    have hgm : StronglyMeasurable fun t : ℝ => g (σ + t * I) := by
      simp only [hg]
      refine StronglyMeasurable.mul (Measurable.stronglyMeasurable (by fun_prop)) ?_
      exact StronglyMeasurable.integral_prod_right (f := fun (t : ℝ) a =>
        (V a : ℂ) ^ (-((σ : ℂ) + t * I)))
        (Measurable.stronglyMeasurable (by unfold Function.uncurry; fun_prop))
    have h := verticalIntegrable_Gamma_smul_of_norm_le (g := g) (σ := σ)
      (C := 2 ^ σ * ∫ a, V a ^ (-σ) ∂μ) (m := 0)
      (fun n => (lt_of_le_of_lt (neg_nonpos.2 n.cast_nonneg) hσ).ne') hgm.aestronglyMeasurable
      (.of_forall fun t => ?_)
    · refine h.congr (.of_forall fun t => ?_)
      simp only [hmellin, hg, smul_eq_mul]
      ring
    have h2 : ‖(2 : ℂ) ^ ((σ : ℂ) + t * I)‖ = 2 ^ σ := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos two_pos, hre]
    have hI : ‖∫ a, (V a : ℂ) ^ (-((σ : ℂ) + t * I)) ∂μ‖ ≤ ∫ a, V a ^ (-σ) ∂μ := by
      refine norm_integral_le_of_norm_le hint (hpos.mono fun a ha => ?_)
      rw [norm_cpow_eq_rpow_re_of_pos ha]
      simp
    rw [pow_zero, mul_one]
    simp only [hg, norm_mul, h2]
    exact mul_le_mul_of_nonneg_left hI (by positivity)
  have hcont : ContinuousAt f u := by
    refine continuous_ofReal.continuousAt.comp (continuousAt_of_dominated (bound := fun _ => 1)
      (.of_forall fun x => Measurable.aestronglyMeasurable (by fun_prop)) ?_
      (integrable_const _) (.of_forall fun a => by fun_prop))
    filter_upwards [Ioi_mem_nhds hu] with x (hx : 0 < x)
    filter_upwards [hpos] with a ha
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg hx.le ha.le)) two_pos.le
  rw [show ((∫ a, Real.exp (-(u * V a) / 2) ∂μ : ℝ) : ℂ) = f u from rfl,
    ← mellinInv_mellin_eq σ f hu hconv hvert hcont]
  unfold mellinInv
  simp_rw [hmellin]

end ProbabilityTheory
