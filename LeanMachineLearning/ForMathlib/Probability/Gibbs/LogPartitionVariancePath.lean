/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianCoord

/-!
# The derivative of a mean log-partition function in the variances of Gaussian fields

Let the energy `e t ω x` depend on a parameter `t`, on a disorder `ω` with standard Gaussian
coordinates `c j`, and on a state `x`. Suppose that the coordinate `c j` enters with a coefficient
`b j t`. Then the derivative of `𝔼 log ∫ exp (e t ω x) dμ(x)` in `t` contains the products
`b j t * c j ω`, and Gaussian integration by parts replaces them by
`b j t * b' j t * (⟨∂ⱼ² e + (∂ⱼ e)²⟩ - ⟨∂ⱼ e⟩²)`. For `b j = √(a j)` this product is `a' j / 2`, so
the singular factor `1 / √(a j)` does not appear in the result. This is the rule
`d/da 𝔼 L = 𝔼 ∂² L / 2` for the log-partition function `L`. The energy can have a further
derivative in `t`. For instance, a Gaussian field which is averaged inside the partition function
contributes such a term.

The state space is any measure space, and the energy need not be bounded. The hypotheses are an
envelope `H` for the derivatives of the energy, and an integrable bound `K ω` for the Gibbs
average of `H`. They hold for a finite measure and bounded derivatives, and for confined energies
on a finite-dimensional space.

## Main results

* `MeasureTheory.hasDerivAt_integral_tilted_moving_of_ae_envelope`: the derivative of a Gibbs
  average, where the observable depends on the parameter and need not be bounded.
* `ProbabilityTheory.IsStdGaussianCoord.integral_mul_integral_tilted_of_envelope`: Gaussian
  integration by parts for a Gibbs average of the derivative of the energy.
* `ProbabilityTheory.hasDerivAt_integral_log_integral_exp_of_gaussianCoord`: the derivative of the
  mean log-partition function.
-/

@[expose] public section

open MeasureTheory Filter Topology Function

namespace MeasureTheory

private theorem envelope_one_add_norm_mul_one_add_abs {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (F : V) (d : ℝ) :
    1 ≤ (1 + ‖F‖) * (1 + |d|) ∧ ‖F‖ ≤ (1 + ‖F‖) * (1 + |d|) ∧ |d| ≤ (1 + ‖F‖) * (1 + |d|) ∧
      ‖d • F‖ ≤ (1 + ‖F‖) * (1 + |d|) := by
  have h1 := norm_nonneg F
  have h2 := abs_nonneg d
  have h3 := mul_nonneg h1 h2
  rw [norm_smul, Real.norm_eq_abs]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h1, h2, h3]

/-- **Derivative of a moving, unbounded observable under a varying tilt.** If
`(1 + ‖F r‖) (1 + |∂_r e|) exp (e r)` and `‖∂_r F‖ exp (e r)` are bounded by an integrable function
for all `r` near `t`, then `r ↦ ⟨F r⟩_{e r}` has the derivative
`⟨∂_t F⟩ + ⟨∂_t e • F⟩ - ⟨∂_t e⟩ • ⟨F⟩` at `t`. -/
theorem hasDerivAt_integral_tilted_moving_of_ae_envelope {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure α} [NeZero μ]
    {e e' : ℝ → α → ℝ} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (he : ∀ r ∈ s, AEStronglyMeasurable (e r) μ) (he' : AEStronglyMeasurable (e' t) μ)
    {F F' : ℝ → α → V} (hF : ∀ r ∈ s, AEStronglyMeasurable (F r) μ)
    (hF' : AEStronglyMeasurable (F' t) μ) {b : α → ℝ} (hb : Integrable b μ)
    (hbd : ∀ᵐ a ∂μ, ∀ r ∈ s, (1 + ‖F r a‖) * (1 + |e' r a|) * Real.exp (e r a) ≤ b a)
    (hbd' : ∀ᵐ a ∂μ, ∀ r ∈ s, ‖F' r a‖ * Real.exp (e r a) ≤ b a)
    (hd : ∀ᵐ a ∂μ, ∀ r ∈ s, HasDerivAt (fun q => e q a) (e' r a) r)
    (hFd : ∀ᵐ a ∂μ, ∀ r ∈ s, HasDerivAt (fun q => F q a) (F' r a) r) :
    HasDerivAt (fun r => ∫ a, F r a ∂μ.tilted (e r))
      ((∫ a, F' t a ∂μ.tilted (e t)) + ((∫ a, e' t a • F t a ∂μ.tilted (e t)) -
        (∫ a, e' t a ∂μ.tilted (e t)) • ∫ a, F t a ∂μ.tilted (e t))) t := by
  have ht : t ∈ s := mem_of_mem_nhds hs
  have hle (r : ℝ) (a : α) := envelope_one_add_norm_mul_one_add_abs (F r a) (e' r a)
  have key : ∀ᵐ a ∂μ, ∀ r ∈ s, ∀ c : ℝ, c ≤ (1 + ‖F r a‖) * (1 + |e' r a|) →
      c * Real.exp (e r a) ≤ b a := hbd.mono fun a h r hr c hc =>
    (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans (h r hr)
  have hexp (r) (hr : r ∈ s) : AEStronglyMeasurable (fun a => Real.exp (e r a)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable (he r hr)
  have hi {g : α → V} (hg : AEStronglyMeasurable g μ)
      (h : ∀ᵐ a ∂μ, ‖g a‖ * Real.exp (e t a) ≤ b a) :
      Integrable (fun a => Real.exp (e t a) • g a) μ :=
    hb.mono' ((hexp t ht).smul hg) (h.mono fun a ha => by
      rwa [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm])
  have hZi : Integrable (fun a => Real.exp (e t a)) μ := by
    refine hb.mono' (hexp t ht) (key.mono fun a h => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← one_mul (Real.exp _)]
    exact h t ht 1 (hle t a).1
  have h1 := hi (hF t ht) (key.mono fun a h => h t ht _ (hle t a).2.1)
  have h2 := hi hF' (hbd'.mono fun a h => h t ht)
  have h3 := hi (he'.smul (hF t ht)) (key.mono fun a h => h t ht _ (hle t a).2.2.2)
  have hnum : HasDerivAt (fun r => ∫ a, Real.exp (e r a) • F r a ∂μ)
      (∫ a, (Real.exp (e t a) • F' t a + Real.exp (e t a) • (e' t • F t) a) ∂μ) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun a => b a + b a)
      (F' := fun r a => Real.exp (e r a) • F' r a + Real.exp (e r a) • (e' r • F r) a) hs
      (eventually_of_mem hs fun r hr => (hexp r hr).smul (hF r hr)) h1 (h2.add h3).1 ?_
      (hb.add hb) ?_).2
    · filter_upwards [key, hbd'] with a h h' r hr
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      · exact h' r hr
      · exact h r hr _ (hle r a).2.2.2
    · filter_upwards [hd, hFd] with a h h' r hr
      exact ((h r hr).exp.smul (h' r hr)).congr_deriv (by rw [Pi.smul_apply', smul_smul])
  have hden : HasDerivAt (fun r => ∫ a, Real.exp (e r a) ∂μ) (∫ a, Real.exp (e t a) * e' t a ∂μ)
      t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := b)
      (F' := fun r a => Real.exp (e r a) * e' r a) hs (eventually_of_mem hs hexp) hZi
      ((hexp t ht).mul he') ?_ hb (hd.mono fun a h r hr => (h r hr).exp)).2
    filter_upwards [key] with a h r hr
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm, Real.norm_eq_abs]
    exact h r hr _ (hle r a).2.2.1
  have hZ := (integral_exp_pos hZi).ne'
  rw [integral_add h2 h3] at hnum
  simp_rw [integral_tilted_eq_inv_smul]
  refine ((hden.inv hZ).smul hnum).congr_deriv ?_
  simp only [Pi.inv_apply, Pi.smul_apply', smul_eq_mul, smul_add, smul_smul, neg_div, neg_smul]
  rw [add_assoc, sub_eq_add_neg]
  congr 3
  field_simp

end MeasureTheory

namespace ProbabilityTheory

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {μ : Measure X}

/-- A tilted measure is a probability measure, and it integrates every observable with an envelope
`H ≥ 1` such that `H exp e` is dominated by an integrable function. -/
theorem isProbabilityMeasure_and_integrable_tilted_of_envelope [NeZero μ] {e H : X → ℝ}
    (he : Measurable e) (hH : Measurable H) (hH1 : ∀ x, 1 ≤ H x)
    (hdom : ∃ k : X → ℝ, Integrable k μ ∧ ∀ x, H x * Real.exp (e x) ≤ k x) :
    IsProbabilityMeasure (μ.tilted e) ∧ ∀ g : X → ℝ, Measurable g → (∀ x, |g x| ≤ H x) →
      Integrable g (μ.tilted e) ∧ |∫ x, g x ∂μ.tilted e| ≤ ∫ x, H x ∂μ.tilted e := by
  obtain ⟨k, hk, hHk⟩ := hdom
  have hZ : Integrable (fun x => Real.exp (e x)) μ :=
    hk.mono' he.exp.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (le_mul_of_one_le_left (Real.exp_pos _).le (hH1 x)).trans (hHk x))
  have hi {g : X → ℝ} (hg : Measurable g) (hgH : ∀ x, |g x| ≤ H x) :
      Integrable g (μ.tilted e) := by
    refine (integrable_tilted_iff hZ g).2 (hk.mono'
      (he.exp.smul hg).aestronglyMeasurable (ae_of_all _ fun x => ?_))
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hgH x) (Real.exp_pos _).le).trans (hHk x)
  have hH' := hi hH fun x => (abs_of_nonneg (zero_le_one.trans (hH1 x))).le
  exact ⟨isProbabilityMeasure_tilted hZ, fun g hg hgH => ⟨hi hg hgH,
    abs_integral_le_integral_abs.trans (integral_mono (hi hg hgH).abs hH' hgH)⟩⟩

/-- The derivative of a log-partition function, if the derivative of the energy has an envelope
`C H` with `H ≥ 1`, and `H exp e` is dominated by an integrable function near `t`. -/
theorem hasDerivAt_log_integral_exp_of_envelope [NeZero μ] {e e' : ℝ → X → ℝ} {t : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t) (he : ∀ r ∈ s, Measurable (e r)) (he' : Measurable (e' t)) {H : X → ℝ}
    (hH1 : ∀ x, 1 ≤ H x)
    (hdom : ∃ k : X → ℝ, Integrable k μ ∧ ∀ r ∈ s, ∀ x, H x * Real.exp (e r x) ≤ k x) {C : ℝ}
    (hC : 0 ≤ C) (he'H : ∀ r ∈ s, ∀ x, |e' r x| ≤ C * H x)
    (hd : ∀ x, ∀ r ∈ s, HasDerivAt (fun q => e q x) (e' r x) r) :
    HasDerivAt (fun r => Real.log (∫ x, Real.exp (e r x) ∂μ)) (∫ x, e' t x ∂μ.tilted (e t)) t := by
  have ht := mem_of_mem_nhds hs
  obtain ⟨k, hk, h⟩ := hdom
  refine hasDerivAt_log_integral_exp_of_dominated hs
    (eventually_of_mem hs fun q hq => (he q hq).exp.aestronglyMeasurable)
    (hk.mono' (he t ht).exp.aestronglyMeasurable (ae_of_all _ fun x => ?_))
    (he'.mul (he t ht).exp).aestronglyMeasurable (hk.const_mul C)
    (ae_of_all _ fun x q hq => ?_) (ae_of_all _ hd)
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (le_mul_of_one_le_left (Real.exp_pos _).le (hH1 x)).trans (h t ht x)
  · rw [abs_mul, Real.abs_exp]
    refine (mul_le_mul_of_nonneg_right (he'H q hq x) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h q hq x) hC

private theorem abs_integral_add_sq_sub_sq_integral_le {ν : Measure X} [IsProbabilityMeasure ν]
    {a a' : X → ℝ} {K : ℝ} (ha' : Integrable a' ν) (ha : Integrable (fun x => a x ^ 2) ν)
    (h' : |∫ x, a' x ∂ν| ≤ K) (h : |∫ x, a x ^ 2 ∂ν| ≤ K) :
    |(∫ x, (a' x + a x ^ 2) ∂ν) - (∫ x, a x ∂ν) ^ 2| ≤ 2 * K := by
  have h1 := sq_integral_le_integral_sq ha (P := ν)
  have h2 := sq_nonneg (∫ x, a x ∂ν)
  have h3 := abs_le.1 h'
  have h4 := (le_abs_self _).trans h
  rw [integral_add ha' ha, abs_le]
  constructor <;> linarith only [h1, h2, h3.1, h3.2, h4]

private theorem one_add_abs_mul_one_add_abs_mul_le {a b H : ℝ} (h1 : 1 ≤ H) (ha : |a| ≤ H)
    (ha2 : a ^ 2 ≤ H) : (1 + |a|) * (1 + |b * a|) ≤ (2 + 2 * |b|) * H := by
  rw [← sq_abs] at ha2
  have h2 := mul_le_mul_of_nonneg_left ha2 (abs_nonneg b)
  have h3 := mul_le_mul_of_nonneg_left ha (abs_nonneg b)
  rw [abs_mul]
  linarith only [h2, h3, ha, h1]

private theorem abs_add_sum_mul_mul_le {J : Type*} [Fintype J] {v B H : ℝ} {b c a : J → ℝ}
    (hv : |v| ≤ H) (hb : ∀ j, |b j| ≤ B) (ha : ∀ j, |a j| ≤ H) :
    |v + ∑ j, b j * c j * a j| ≤ (1 + ∑ j, B * |c j|) * H := by
  rw [add_mul, one_mul, Finset.sum_mul]
  refine (abs_add_le _ _).trans (add_le_add hv ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)))
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hb j) (abs_nonneg _)) (ha j) (abs_nonneg _)
    (mul_nonneg ((abs_nonneg _).trans (hb j)) (abs_nonneg _))

private theorem integral_add_sum_mul_mul {J : Type*} [Fintype J] {ν : Measure X} {v : X → ℝ}
    {a : J → X → ℝ} (hv : Integrable v ν) (ha : ∀ j, Integrable (a j) ν) (b c : J → ℝ) :
    ∫ x, (v x + ∑ j, b j * c j * a j x) ∂ν =
      (∫ x, v x ∂ν) + ∑ j, b j * (c j * ∫ x, a j x ∂ν) := by
  rw [integral_add hv (integrable_finsetSum _ fun j _ => (ha j).const_mul _),
    integral_finsetSum _ fun j _ => (ha j).const_mul _]
  simp only [integral_const_mul, mul_assoc]

/-- **Gaussian integration by parts for the Gibbs average of a derivative of the energy.** Let `c`
be a standard Gaussian coordinate of the disorder, along whose lines the energy has the derivative
`b a` and `a` has the derivative `b a'`. Let `H ≥ 1` be an envelope of `a`, `a²` and `a'`, whose
Gibbs average is at most `K ω`. Then `𝔼 [c ⟨a⟩] = b 𝔼 [⟨a' + a²⟩ - ⟨a⟩²]`, and both sides are
integrable. -/
theorem IsStdGaussianCoord.integral_mul_integral_tilted_of_envelope [NeZero μ]
    {c : Ω → ℝ} {upd : Ω → ℝ → Ω} (hP : IsStdGaussianCoord P c upd) (hcm : Measurable c)
    (hupd : ∀ ω, upd ω (c ω) = ω) {e a a' : Ω → X → ℝ} (he : Measurable (uncurry e))
    (ha : Measurable (uncurry a)) (ha' : Measurable (uncurry a')) {b : ℝ}
    (hed : ∀ ω x τ, HasDerivAt (fun q => e (upd ω q) x) (b * a (upd ω τ) x) τ)
    (had : ∀ ω x τ, HasDerivAt (fun q => a (upd ω q) x) (b * a' (upd ω τ) x) τ)
    {H : X → ℝ} (hH : Measurable H) (hH1 : ∀ x, 1 ≤ H x)
    (haH : ∀ ω x, |a ω x| ≤ H x) (haH2 : ∀ ω x, a ω x ^ 2 ≤ H x) (ha'H : ∀ ω x, |a' ω x| ≤ H x)
    (hdom : ∀ ω, ∃ k : X → ℝ, Integrable k μ ∧ ∀ᶠ τ in 𝓝 (c ω), ∀ x,
      H x * Real.exp (e (upd ω τ) x) ≤ k x)
    {K : Ω → ℝ} (hK : ∀ ω, ∫ x, H x ∂μ.tilted (e ω) ≤ K ω) (hKi : Integrable K P)
    (hcK : Integrable (fun ω => |c ω| * K ω) P) :
    Integrable (fun ω => c ω * ∫ x, a ω x ∂μ.tilted (e ω)) P ∧
    Integrable (fun ω => (∫ x, (a' ω x + a ω x ^ 2) ∂μ.tilted (e ω)) -
      (∫ x, a ω x ∂μ.tilted (e ω)) ^ 2) P ∧
    ∫ ω, c ω * ∫ x, a ω x ∂μ.tilted (e ω) ∂P =
      b * ∫ ω, ((∫ x, (a' ω x + a ω x ^ 2) ∂μ.tilted (e ω)) -
        (∫ x, a ω x ∂μ.tilted (e ω)) ^ 2) ∂P := by
  have hν (ω) := isProbabilityMeasure_and_integrable_tilted_of_envelope (μ := μ) (e := e ω)
    he.of_uncurry_left hH hH1 ((hdom ω).imp fun k h => ⟨h.1, by
      simpa only [hupd] using h.2.self_of_nhds⟩)
  have hνp (ω) : IsProbabilityMeasure (μ.tilted (e ω)) := (hν ω).1
  have hs2 (ω x) : |a ω x ^ 2| ≤ H x := (abs_of_nonneg (sq_nonneg _)).trans_le (haH2 ω x)
  have hA (ω) := (hν ω).2 (a ω) ha.of_uncurry_left (haH ω)
  have hA' (ω) := (hν ω).2 (a' ω) ha'.of_uncurry_left (ha'H ω)
  have hA2 (ω) := (hν ω).2 (fun x => a ω x ^ 2) (ha.of_uncurry_left.pow_const 2) (hs2 ω)
  have hAm := measurable_integral_tilted_dep (μ := μ) he ha
  have hJm : Measurable fun ω => (∫ x, (a' ω x + a ω x ^ 2) ∂μ.tilted (e ω)) -
      (∫ x, a ω x ∂μ.tilted (e ω)) ^ 2 :=
    (measurable_integral_tilted_dep (μ := μ) he (ha'.add (ha.pow_const 2))).sub (hAm.pow_const 2)
  have hi1 : Integrable (fun ω => c ω * ∫ x, a ω x ∂μ.tilted (e ω)) P :=
    hcK.mono' (hcm.mul hAm).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hA ω).2.trans (hK ω)) (abs_nonneg _))
  have hi2 : Integrable (fun ω => (∫ x, (a' ω x + a ω x ^ 2) ∂μ.tilted (e ω)) -
      (∫ x, a ω x ∂μ.tilted (e ω)) ^ 2) P :=
    (hKi.const_mul 2).mono' hJm.aestronglyMeasurable (ae_of_all _ fun ω =>
      abs_integral_add_sq_sub_sq_integral_le (hA' ω).1 (hA2 ω).1 ((hA' ω).2.trans (hK ω))
        ((hA2 ω).2.trans (hK ω)))
  refine ⟨hi1, hi2, ?_⟩
  rw [← integral_const_mul]
  refine hP _ _ hi1 (hi2.const_mul b) fun ω => ?_
  obtain ⟨k, hk, h⟩ := hdom ω
  have hline {f : Ω → X → ℝ} (hf : Measurable (uncurry f)) (τ : ℝ) :
      AEStronglyMeasurable (f (upd ω τ)) μ := hf.of_uncurry_left.aestronglyMeasurable
  have hb0 : 0 ≤ 2 + 2 * |b| := by positivity
  have h' := hasDerivAt_integral_tilted_moving_of_ae_envelope (μ := μ) h
    (e := fun τ => e (upd ω τ)) (e' := fun τ x => b * a (upd ω τ) x) (F := fun τ => a (upd ω τ))
    (F' := fun τ x => b * a' (upd ω τ) x) (fun τ _ => hline he τ) ((hline ha _).const_mul b)
    (fun τ _ => hline ha τ) ((hline ha' _).const_mul b) (hk.const_mul (2 + 2 * |b|))
    (ae_of_all _ fun x τ hτ => ?_) (ae_of_all _ fun x τ hτ => ?_)
    (ae_of_all _ fun x τ _ => hed ω x τ) (ae_of_all _ fun x τ _ => had ω x τ)
  · refine h'.congr_deriv ?_
    simp only [hupd, smul_eq_mul, integral_const_mul, mul_assoc, ← pow_two]
    rw [integral_add (hA' ω).1 (hA2 ω).1]
    ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hτ x) hb0)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (one_add_abs_mul_one_add_abs_mul_le (hH1 x) (haH _ x)
      (haH2 _ x)) (Real.exp_pos _).le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hτ x) hb0)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h3 := mul_le_mul_of_nonneg_left (ha'H (upd ω τ) x) (abs_nonneg b)
    have h4 := mul_nonneg (abs_nonneg b) (zero_le_one.trans (hH1 x))
    rw [Real.norm_eq_abs, abs_mul]
    linarith only [h3, h4, hH1 x]

/-- **The derivative of a mean log-partition function in the variances of Gaussian fields.** Let
`c j` be standard Gaussian coordinates of the disorder. Near `t` the energy has the derivative
`v + ∑ j, b' j * c j * a j` in the parameter, and at `t` it has the derivative `b j * a j` along the
lines of `c j`, where `a j` has the derivative `b j * a' j`. This is the case if `c j` enters the
energy with the coefficient `b j`, and `b' j` is the derivative of `b j`. Let `H ≥ 1` be an envelope
of `v`, `a j`, `a j ^ 2` and `a' j`, whose Gibbs average is at most `K ω`, with `K` and `c j * K`
integrable. Then the derivative of `𝔼 log ∫ exp e dμ` is
`𝔼 [⟨v⟩ + ∑ j, b' j * b j * (⟨a' j + a j ^ 2⟩ - ⟨a j⟩ ^ 2)]`.
If `b j` is the square root of a variance, then `b' j * b j` is half of the derivative of the
variance. -/
theorem hasDerivAt_integral_log_integral_exp_of_gaussianCoord {J : Type*} [Fintype J] [SFinite μ]
    [NeZero μ] {c : J → Ω → ℝ} {upd : J → Ω → ℝ → Ω} (hP : ∀ j, IsStdGaussianCoord P (c j) (upd j))
    (hcm : ∀ j, Measurable (c j)) (hupd : ∀ j ω, upd j ω (c j ω) = ω) {t : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t) {e v : ℝ → Ω → X → ℝ} {a : ℝ → J → Ω → X → ℝ} {a' : J → Ω → X → ℝ}
    {b : J → ℝ} {b' : ℝ → J → ℝ} (he : ∀ r ∈ s, Measurable (uncurry (e r)))
    (hv : ∀ r ∈ s, Measurable (uncurry (v r))) (ha : ∀ r ∈ s, ∀ j, Measurable (uncurry (a r j)))
    (ha' : ∀ j, Measurable (uncurry (a' j)))
    (hd : ∀ ω x, ∀ r ∈ s,
      HasDerivAt (fun q => e q ω x) (v r ω x + ∑ j, b' r j * c j ω * a r j ω x) r)
    (hed : ∀ j ω x τ, HasDerivAt (fun q => e t (upd j ω q) x) (b j * a t j (upd j ω τ) x) τ)
    (had : ∀ j ω x τ, HasDerivAt (fun q => a t j (upd j ω q) x) (b j * a' j (upd j ω τ) x) τ)
    {B : ℝ} (hB : ∀ r ∈ s, ∀ j, |b' r j| ≤ B) {H : X → ℝ} (hH : Measurable H)
    (hH1 : ∀ x, 1 ≤ H x) (hvH : ∀ r ∈ s, ∀ ω x, |v r ω x| ≤ H x)
    (haH : ∀ r ∈ s, ∀ j ω x, |a r j ω x| ≤ H x) (haH2 : ∀ j ω x, a t j ω x ^ 2 ≤ H x)
    (ha'H : ∀ j ω x, |a' j ω x| ≤ H x)
    (hdom : ∀ ω, ∃ k : X → ℝ, Integrable k μ ∧ ∀ r ∈ s, ∀ x, H x * Real.exp (e r ω x) ≤ k x)
    (hdom' : ∀ j ω, ∃ k : X → ℝ, Integrable k μ ∧ ∀ᶠ τ in 𝓝 (c j ω), ∀ x,
      H x * Real.exp (e t (upd j ω τ) x) ≤ k x)
    {K : Ω → ℝ} (hK : ∀ r ∈ s, ∀ ω, ∫ x, H x ∂μ.tilted (e r ω) ≤ K ω) (hKi : Integrable K P)
    (hcK : ∀ j, Integrable (fun ω => |c j ω| * K ω) P)
    (hi : Integrable (fun ω => Real.log (∫ x, Real.exp (e t ω x) ∂μ)) P) :
    HasDerivAt (fun r => ∫ ω, Real.log (∫ x, Real.exp (e r ω x) ∂μ) ∂P)
      (∫ ω, ((∫ x, v t ω x ∂μ.tilted (e t ω)) +
        ∑ j, b' t j * b j * ((∫ x, (a' j ω x + a t j ω x ^ 2) ∂μ.tilted (e t ω)) -
          (∫ x, a t j ω x ∂μ.tilted (e t ω)) ^ 2)) ∂P) t := by
  have ht := mem_of_mem_nhds hs
  have hν (r) (hr : r ∈ s) (ω) := isProbabilityMeasure_and_integrable_tilted_of_envelope (μ := μ)
    (e := e r ω) (he r hr).of_uncurry_left hH hH1 ((hdom ω).imp fun k h => ⟨h.1, h.2 r hr⟩)
  have hbd (r) (hr : r ∈ s) (ω x) : |v r ω x + ∑ j, b' r j * c j ω * a r j ω x| ≤
      (1 + ∑ j, B * |c j ω|) * H x :=
    abs_add_sum_mul_mul_le (hvH r hr ω x) (hB r hr) fun j => haH r hr j ω x
  have hC0 (ω) : 0 ≤ 1 + ∑ j, B * |c j ω| :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun j _ =>
      mul_nonneg ((abs_nonneg _).trans (hB t ht j)) (abs_nonneg _))
  have hDm' (r) (hr : r ∈ s) : Measurable fun p : Ω × X =>
      v r p.1 p.2 + ∑ j, b' r j * c j p.1 * a r j p.1 p.2 :=
    (hv r hr).add (Finset.measurable_sum _ fun j _ =>
      (((hcm j).comp measurable_fst).const_mul _).mul (ha r hr j))
  have hder (ω) (r) (hr : r ∈ interior s) := hasDerivAt_log_integral_exp_of_envelope
    (mem_interior_iff_mem_nhds.1 hr) (e := fun q => e q ω)
    (e' := fun q x => v q ω x + ∑ j, b' q j * c j ω * a q j ω x)
    (fun q hq => (he q hq).of_uncurry_left)
    ((hDm' r (interior_subset hr)).comp measurable_prodMk_left) hH1 (hdom ω) (hC0 ω)
    (fun q hq => hbd q hq ω) (hd ω)
  have hstein (j : J) := (hP j).integral_mul_integral_tilted_of_envelope (hcm j) (hupd j) (he t ht)
    (ha t ht j) (ha' j) (hed j) (had j) hH hH1 (haH t ht j) (haH2 j) (ha'H j) (hdom' j) (hK t ht)
    hKi (hcK j)
  have hv' (ω) := (hν t ht ω).2 (v t ω) (hv t ht).of_uncurry_left (hvH t ht ω)
  have hvi : Integrable (fun ω => ∫ x, v t ω x ∂μ.tilted (e t ω)) P :=
    hKi.mono' (measurable_integral_tilted_dep (he t ht) (hv t ht)).aestronglyMeasurable
      (ae_of_all _ fun ω => (hv' ω).2.trans (hK t ht ω))
  have hD (ω) : ∫ x, (v t ω x + ∑ j, b' t j * c j ω * a t j ω x) ∂μ.tilted (e t ω) =
      (∫ x, v t ω x ∂μ.tilted (e t ω)) +
        ∑ j, b' t j * (c j ω * ∫ x, a t j ω x ∂μ.tilted (e t ω)) :=
    integral_add_sum_mul_mul (hv' ω).1 (fun j => ((hν t ht ω).2 (a t j ω)
      (ha t ht j).of_uncurry_left (haH t ht j ω)).1) (b' t) fun j => c j ω
  have hbi : Integrable (fun ω => (1 + ∑ j, B * |c j ω|) * K ω) P := by
    simp only [add_mul, one_mul, Finset.sum_mul, mul_assoc]
    exact hKi.add (integrable_finsetSum _ fun j _ => (hcK j).const_mul B)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (interior_mem_nhds.2 hs)
    (eventually_of_mem hs fun r hr => ((he r hr).exp.stronglyMeasurable.integral_prod_right'
      (ν := μ)).measurable.log.aestronglyMeasurable) hi
    (measurable_integral_tilted_dep (he t ht) (hDm' t ht)).aestronglyMeasurable
    (ae_of_all _ fun ω r hr => ?_) hbi (ae_of_all _ fun ω r hr => hder ω r hr)).2
  · refine hmain.congr_deriv ?_
    rw [integral_congr_ae (ae_of_all _ hD), integral_add hvi (integrable_finsetSum _ fun j _ =>
      (hstein j).1.const_mul _), integral_add hvi (integrable_finsetSum _ fun j _ =>
      (hstein j).2.1.const_mul _), integral_finsetSum _ fun j _ => (hstein j).1.const_mul _,
      integral_finsetSum _ fun j _ => (hstein j).2.1.const_mul _]
    simp only [integral_const_mul, (hstein _).2.2, mul_assoc]
  · have hr' := interior_subset hr
    have hHi := ((hν r hr' ω).2 H hH fun x => (abs_of_nonneg (zero_le_one.trans (hH1 x))).le).1
    refine (norm_integral_le_of_norm_le (hHi.const_mul _) (ae_of_all _ (hbd r hr' ω))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hK r hr' ω) (hC0 ω)

end ProbabilityTheory
