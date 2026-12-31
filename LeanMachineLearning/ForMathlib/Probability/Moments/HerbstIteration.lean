/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Analysis.Complex.Exponential
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.DoublingInequality
import Mathlib.Probability.Moments.MGFAnalytic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponential
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.AlmostSureLimit

/-!
# Exponential moments from a variance bound

Herbst's iteration converts a variance bound for exponentials of bounded truncations into a
centered exponential moment bound. The argument applies to a real random variable on any
probability space.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Springer (2011), Section 3.4.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Equation (3.6), where integrability is assumed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace ProbabilityTheory

/-- **One step of Herbst's iteration.** A bound for the variance of `exp (t X / 2)` bounds the
exponential moment at `t` by the square of the one at `t / 2`. -/
theorem integral_exp_mul_le_inv_mul_sq_of_variance_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) {V t : ℝ}
    (hi : Integrable (fun x => Real.exp (t * X x)) μ) (ht : t ^ 2 * V / 4 < 1)
    (hV : Var[fun x => Real.exp (t / 2 * X x); μ] ≤
      V * (t / 2) ^ 2 * ∫ x, Real.exp (t * X x) ∂μ) :
    ∫ x, Real.exp (t * X x) ∂μ ≤
      (1 - t ^ 2 * V / 4)⁻¹ * (∫ x, Real.exp (t / 2 * X x) ∂μ) ^ 2 := by
  have hsq (x : Ω) : Real.exp (t / 2 * X x) ^ 2 = Real.exp (t * X x) := by
    rw [← Real.exp_natCast_mul]
    push_cast
    ring_nf
  have hL : MemLp (fun x => Real.exp (t / 2 * X x)) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hX.const_mul _).exp.aestronglyMeasurable).2 ?_
    simpa only [hsq] using hi
  rw [variance_eq_sub hL] at hV
  simp only [Pi.pow_apply, hsq] at hV
  rw [← div_eq_inv_mul, le_div_iff₀ (sub_pos.2 ht)]
  linarith only [hV]

/-- For `0 ≤ x ≤ q < 1` one has `1 / (1 - x) ≤ exp (x / (1 - q))`. -/
theorem _root_.Real.inv_one_sub_le_exp_div {x q : ℝ} (hx : 0 ≤ x) (hxq : x ≤ q) (hq : q < 1) :
    (1 - x)⁻¹ ≤ Real.exp (x / (1 - q)) := by
  have hx1 : 0 < 1 - x := sub_pos.2 (hxq.trans_lt hq)
  have h : (1 - x)⁻¹ = x / (1 - x) + 1 := by field_simp; ring
  rw [h]
  exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.2
    (div_le_div_of_nonneg_left hx (sub_pos.2 hq) (sub_le_sub_left hxq 1)))

private theorem integral_exp_mul_le_of_variance_exp_mul_le_of_integral_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEMeasurable X μ) (hmean : ∫ x, X x ∂μ = 0) {C V lam : ℝ}
    (hC : ∀ᵐ x ∂μ, |X x| ≤ C) (hV₀ : 0 ≤ V)
    (hV : ∀ c : ℝ, c ^ 2 * V < 1 → Var[fun x => Real.exp (c * X x); μ] ≤
      V * c ^ 2 * ∫ x, Real.exp (2 * c * X x) ∂μ) (hlam : lam ^ 2 * V < 4) :
    (∫ x, Real.exp (lam * X x) ∂μ) ≤ ((1 - lam ^ 2 * V / 4) ^ 2)⁻¹ := by
  have hExp (t : ℝ) : Integrable (fun x => Real.exp (t * X x)) μ :=
    integrable_exp_of_ae_le (hX.const_mul t) (C := |t| * C) (hC.mono fun x hx =>
      (le_abs_self _).trans (by rw [abs_mul]; gcongr))
  have hset : integrableExpSet X μ = Set.univ := Set.eq_univ_of_forall hExp
  -- The exponential moment is `1 + o(t)`, since the mean vanishes.
  have hsmall : (fun t => mgf X μ t - 1) =o[𝓝 0] fun t => t := by
    have h := hasDerivAt_iff_isLittleO_nhds_zero.1
      (hasDerivAt_mgf (X := X) (μ := μ) (t := 0) (by rw [hset, interior_univ]; trivial))
    simpa [hmean] using h
  have hle (t : ℝ) (ht : t ∈ Set.uIcc 0 lam) : t ^ 2 * V < 4 := by
    have h1 : |t| ≤ |lam| := by simpa using Set.abs_sub_left_of_mem_uIcc ht
    exact (mul_le_mul_of_nonneg_right (sq_le_sq.2 h1) hV₀).trans_lt hlam
  have h := Real.le_inv_sq_of_one_sub_mul_le_sq_half (g := mgf X μ) (a := V / 4) (x := lam)
    (by positivity) (by linarith) (fun _ _ => mgf_nonneg) (fun t ht => ?_)
    (hsmall.mono nhdsWithin_le_nhds)
  · rwa [show V / 4 * lam ^ 2 = lam ^ 2 * V / 4 by ring] at h
  · have ht4 := hle t ht
    have hone := integral_exp_mul_le_inv_mul_sq_of_variance_le hX (hExp t) (V := V) (by linarith)
      (by simpa only [mul_div_cancel₀ t (two_ne_zero' ℝ)] using hV (t / 2) (by linarith))
    rwa [← div_eq_inv_mul, le_div_iff₀' (by linarith),
      show t ^ 2 * V / 4 = V / 4 * t ^ 2 by ring] at hone

private theorem integral_exp_mul_sub_integral_le_of_variance_exp_mul_le_of_ae_bounded
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEMeasurable X μ) {C V lam : ℝ}
    (hC : ∀ᵐ x ∂μ, |X x| ≤ C) (hV₀ : 0 ≤ V)
    (hV : ∀ c : ℝ, c ^ 2 * V < 1 → Var[fun x => Real.exp (c * X x); μ] ≤
      V * c ^ 2 * ∫ x, Real.exp (2 * c * X x) ∂μ) (hlam : lam ^ 2 * V < 4) :
    (∫ x, Real.exp (lam * (X x - ∫ y, X y ∂μ)) ∂μ) ≤ ((1 - lam ^ 2 * V / 4) ^ 2)⁻¹ := by
  let m := ∫ x, X x ∂μ
  let Y : Ω → ℝ := fun x => X x - m
  have hY : AEMeasurable Y μ := hX.sub_const _
  have hYi : ∀ᵐ x ∂μ, |Y x| ≤ C + |m| :=
    hC.mono fun x hx => (abs_sub _ _).trans (add_le_add hx le_rfl)
  have hmean : ∫ x, Y x ∂μ = 0 := by
    simp only [Y, integral_sub (Integrable.of_bound hX.aestronglyMeasurable C hC)
      (integrable_const m), integral_const, probReal_univ, one_smul, m, sub_self]
  apply integral_exp_mul_le_of_variance_exp_mul_le_of_integral_eq_zero hY hmean hYi hV₀ _ hlam
  intro c hc
  have he (d : ℝ) (x : Ω) : Real.exp (d * Y x) = Real.exp (-(d * m)) * Real.exp (d * X x) := by
    rw [← Real.exp_add, show d * Y x = -(d * m) + d * X x by dsimp [Y]; ring]
  simp_rw [he]
  rw [variance_const_mul, integral_const_mul,
    show Real.exp (-(2 * c * m)) = Real.exp (-(c * m)) ^ 2 by
      rw [← Real.exp_natCast_mul]
      push_cast
      congr 1
      ring]
  calc
    _ ≤ Real.exp (-(c * m)) ^ 2 * (V * c ^ 2 * ∫ x, Real.exp (2 * c * X x) ∂μ) :=
      mul_le_mul_of_nonneg_left (hV c hc) (sq_nonneg _)
    _ = _ := by ring


private theorem nonneg_of_variance_exp_truncation_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {V : ℝ}
    (hV : ∀ (n : ℕ) (c : ℝ), c ^ 2 * V < 1 →
      Var[fun x => Real.exp (c * max (-(n : ℝ)) (min n (X x))); μ] ≤
        V * c ^ 2 * ∫ x, Real.exp (2 * c * max (-(n : ℝ)) (min n (X x))) ∂μ)
    : 0 ≤ V := by
  by_contra! hn
  have ht : (1 : ℝ) ^ 2 * V < 1 := by linarith
  have h := (variance_nonneg _ μ).trans (hV 0 1 ht)
  exact hn.not_ge (by simpa [max_eq_left (min_le_left (0 : ℝ) _)] using h)

/-- **Centered exponential moments bound the product of the moments at opposite parameters.** The
centering `m` cancels in the product. -/
theorem lintegral_exp_mul_prod_lintegral_exp_neg_le_of_integral_exp_mul_sub_le {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {t m B : ℝ}
    (hi : ∀ s, Integrable (fun x => Real.exp (s * X x)) μ)
    (h₁ : ∫ x, Real.exp (t * (X x - m)) ∂μ ≤ B)
    (h₂ : ∫ x, Real.exp (-t * (X x - m)) ∂μ ≤ B) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t * X x)) ∂μ) *
      (∫⁻ x, ENNReal.ofReal (Real.exp (-(t * X x))) ∂μ) ≤ ENNReal.ofReal B ^ 2 := by
  have hpos (s : ℝ) (Y : Ω → ℝ) : 0 ≤ ∫ x, Real.exp (s * Y x) ∂μ :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  have he (s : ℝ) (x : Ω) :
      Real.exp (s * X x) = Real.exp (s * m) * Real.exp (s * (X x - m)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hB : 0 ≤ B := (hpos t fun x => X x - m).trans h₁
  simp_rw [← neg_mul, ← ofReal_integral_eq_lintegral_ofReal (hi _)
    (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  rw [← ENNReal.ofReal_mul (hpos t X), ← ENNReal.ofReal_pow hB]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [he, integral_const_mul]
  rw [mul_mul_mul_comm, ← Real.exp_add, show t * m + -t * m = 0 by ring]
  rw [Real.exp_zero, one_mul, pow_two]
  exact mul_le_mul h₁ h₂ (hpos _ fun x => X x - m) hB

/-- **Fatou's lemma for exponential moments.** Bounds for the exponential moments pass to an almost
everywhere limit, and the exponential of the limit is integrable. -/
theorem integrable_and_integral_exp_le_of_ae_tendsto {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {X : Ω → ℝ} {Y : ι → Ω → ℝ}
    {B : ℝ} (hY : ∀ n, Integrable (fun x ↦ Real.exp (Y n x)) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ Y n x) l (𝓝 (X x)))
    (hB : ∀ n, ∫ x, Real.exp (Y n x) ∂μ ≤ B) :
    Integrable (fun x ↦ Real.exp (X x)) μ ∧ ∫ x, Real.exp (X x) ∂μ ≤ B := by
  have h0 (Z : Ω → ℝ) : 0 ≤ᵐ[μ] fun x ↦ Real.exp (Z x) := ae_of_all _ fun _ ↦ (Real.exp_pos _).le
  have hlim' : ∀ᵐ x ∂μ, Tendsto (fun n ↦ Real.exp (Y n x)) l (𝓝 (Real.exp (X x))) :=
    hlim.mono fun x hx ↦ Real.continuous_exp.continuousAt.tendsto.comp hx
  have key : ∫⁻ x, ENNReal.ofReal (Real.exp (X x)) ∂μ ≤ ENNReal.ofReal B := by
    refine lintegral_le_of_tendsto_of_lintegral_le (l := l)
      (fun n ↦ (hY n).aemeasurable.ennreal_ofReal)
      (hlim'.mono fun x hx ↦ ENNReal.tendsto_ofReal hx) fun n ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hY n) (h0 _)]
    exact ENNReal.ofReal_le_ofReal (hB n)
  have hX : Integrable (fun x ↦ Real.exp (X x)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (aemeasurable_of_tendsto_metrizable_ae l
      (fun n ↦ (hY n).aemeasurable) hlim').aestronglyMeasurable (h0 X)).1
      (key.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨n⟩ := l.nonempty_of_neBot
  have hB0 : 0 ≤ B := (integral_nonneg fun _ ↦ (Real.exp_pos _).le).trans (hB n)
  refine ⟨hX, ?_⟩
  rwa [← ENNReal.ofReal_le_ofReal_iff hB0, ofReal_integral_eq_lintegral_ofReal hX (h0 X)]

/-- **Exponential moments from an exponential variance bound.** A variance bound with coefficient
`V * c ^ 2` for the exponentials of the two-sided integer truncations of `X` implies integrability,
and the centered exponential moment at `lam` is at most `(1 - lam ^ 2 * V / 4)⁻²` whenever
`lam ^ 2 * V < 4`. -/
theorem integrable_and_integral_exp_mul_sub_integral_le_inv_of_variance_exp_truncation_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEMeasurable X μ) {V : ℝ}
    (hV : ∀ (n : ℕ) (c : ℝ), c ^ 2 * V < 1 →
      Var[fun x => Real.exp (c * max (-(n : ℝ)) (min n (X x))); μ] ≤
        V * c ^ 2 * ∫ x, Real.exp (2 * c * max (-(n : ℝ)) (min n (X x))) ∂μ)
    {lam : ℝ} (hlam : lam ^ 2 * V < 4) :
    Integrable X μ ∧ Integrable (fun x => Real.exp (lam * (X x - ∫ y, X y ∂μ))) μ ∧
      (∫ x, Real.exp (lam * (X x - ∫ y, X y ∂μ)) ∂μ) ≤ ((1 - lam ^ 2 * V / 4) ^ 2)⁻¹ := by
  let T (n : ℕ) (x : Ω) := max (-(n : ℝ)) (min n (X x))
  let m (g : Ω → ℝ) := ∫ x, g x ∂μ
  let B (t : ℝ) := ((1 - t ^ 2 * V / 4) ^ 2)⁻¹
  have hV₀ : 0 ≤ V := nonneg_of_variance_exp_truncation_le hV
  have hTm (n : ℕ) : AEMeasurable (T n) μ := aemeasurable_const.max (aemeasurable_const.min hX)
  have hTn (n : ℕ) (x : Ω) : |T n x| ≤ n := abs_max_neg_min_left_le n.cast_nonneg _
  have hTx (n : ℕ) (x : Ω) : |T n x| ≤ |X x| := TauCeti.abs_max_min_le_abs n.cast_nonneg _
  have hTlim (x : Ω) : Tendsto (fun n => T n x) atTop (𝓝 (X x)) :=
    tendsto_max_neg_min_natCast (X x)
  have hcenter (n : ℕ) (t : ℝ) (ht : t ^ 2 * V < 4) :
      (∫ x, Real.exp (t * (T n x - m (T n))) ∂μ) ≤ B t :=
    integral_exp_mul_sub_integral_le_of_variance_exp_mul_le_of_ae_bounded
      (hTm n) (ae_of_all _ (hTn n)) hV₀ (hV n) ht
  have hTexp (n : ℕ) (t a : ℝ) : Integrable (fun x => Real.exp (t * (T n x - a))) μ := by
    apply integrable_exp_of_ae_le (((hTm n).sub_const a).const_mul t) (C := |t| * (n + |a|))
    refine ae_of_all _ fun x => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (hTn n x) le_rfl)) (abs_nonneg _)
  -- The uncentered moments at opposite parameters form a product in which the means cancel.
  have hraw (t : ℝ) (ht : t ^ 2 * V < 4) : Integrable (fun x => Real.exp (t * X x)) μ := by
    have hbound (n : ℕ) := lintegral_exp_mul_prod_lintegral_exp_neg_le_of_integral_exp_mul_sub_le
      (X := T n) (fun s => by simpa only [sub_zero] using hTexp n s 0) (hcenter n t ht)
      (by simpa only [B, neg_sq] using hcenter n (-t) (by simpa only [neg_sq] using ht))
    have htend := lintegral_exp_mul_prod_lintegral_exp_neg_le_of_tendsto
      hTm (ae_of_all _ hTlim) hbound
    exact (integrable_exp_mul_of_lintegral_exp_mul_prod_ne_top hX
      (htend.trans_lt (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)).ne).1
  have hXint : Integrable X μ := by
    apply integrable_of_mem_interior_integrableExpSet
    rw [mem_interior_iff_mem_nhds]
    have hc : Continuous fun t : ℝ => t ^ 2 * V := by fun_prop
    have hh : ∀ᶠ t : ℝ in 𝓝 0, t ^ 2 * V < 4 :=
      hc.continuousAt.eventually_lt continuousAt_const (by norm_num)
    exact hh.mono hraw
  have hmlim : Tendsto (fun n => m (T n)) atTop (𝓝 (m X)) :=
    tendsto_integral_of_dominated_convergence (fun x => |X x|)
      (fun n => (hTm n).aestronglyMeasurable) hXint.abs
      (fun n => ae_of_all _ (hTx n)) (ae_of_all _ hTlim)
  exact ⟨hXint, integrable_and_integral_exp_le_of_ae_tendsto (fun n => hTexp n lam (m (T n)))
    (ae_of_all _ fun x => ((hTlim x).sub hmlim).const_mul lam) fun n => hcenter n lam hlam⟩

/-- **Herbst iteration from an exponential variance bound** (Talagrand, Vol. I, Section 3.4), with
the bound in exponential form. -/
theorem integrable_and_integral_exp_mul_sub_integral_le_of_variance_exp_truncation_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEMeasurable X μ) {V : ℝ}
    (hV : ∀ (n : ℕ) (c : ℝ), c ^ 2 * V < 1 →
      Var[fun x => Real.exp (c * max (-(n : ℝ)) (min n (X x))); μ] ≤
        V * c ^ 2 * ∫ x, Real.exp (2 * c * max (-(n : ℝ)) (min n (X x))) ∂μ)
    {lam : ℝ} (hlam : lam ^ 2 * V < 4) :
    Integrable X μ ∧ Integrable (fun x => Real.exp (lam * (X x - ∫ y, X y ∂μ))) μ ∧
      (∫ x, Real.exp (lam * (X x - ∫ y, X y ∂μ)) ∂μ) ≤
        Real.exp (lam ^ 2 * V / (2 - lam ^ 2 * V / 2)) := by
  have hV₀ : 0 ≤ V := nonneg_of_variance_exp_truncation_le hV
  obtain ⟨h1, h2, h3⟩ :=
    integrable_and_integral_exp_mul_sub_integral_le_inv_of_variance_exp_truncation_le hX hV hlam
  have hq : lam ^ 2 * V / 4 < 1 := by linarith
  refine ⟨h1, h2, h3.trans ?_⟩
  rw [← inv_pow]
  refine (pow_le_pow_left₀ (inv_nonneg.2 (sub_nonneg.2 hq.le))
    (Real.inv_one_sub_le_exp_div (by positivity) le_rfl hq) 2).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  have h4 : 1 - lam ^ 2 * V / 4 ≠ 0 := (sub_pos.2 hq).ne'
  rw [show 2 - lam ^ 2 * V / 2 = 2 * (1 - lam ^ 2 * V / 4) by ring]
  push_cast
  field_simp
  ring

/-- On any probability space, Herbst's truncation hypothesis gives a subexponential
moment bound for the centered variable. -/
theorem hasSubexponentialMGF_sub_integral_of_variance_exp_truncation_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEMeasurable X μ) {V : ℝ}
    (hV : ∀ (n : ℕ) (c : ℝ), c ^ 2 * V < 1 →
      Var[fun x => Real.exp (c * max (-(n : ℝ)) (min n (X x))); μ] ≤
        V * c ^ 2 * ∫ x, Real.exp (2 * c * max (-(n : ℝ)) (min n (X x))) ∂μ)
    : HasSubexponentialMGF (fun x => X x - ∫ y, X y ∂μ) (2 * V) (Real.sqrt (V / 2)) μ := by
  have hV₀ : 0 ≤ V := nonneg_of_variance_exp_truncation_le hV
  have h (t : ℝ) (ht : Real.sqrt (V / 2) * |t| ≤ 1) : t ^ 2 * V ≤ 2 := by
    have hsq := pow_le_pow_left₀ (show 0 ≤ Real.sqrt (V / 2) * |t| by positivity) ht 2
    rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs, one_pow] at hsq
    linarith only [hsq]
  have hbound (t : ℝ) (ht : Real.sqrt (V / 2) * |t| ≤ 1) :=
    (integrable_and_integral_exp_mul_sub_integral_le_of_variance_exp_truncation_le hX hV
      ((h t ht).trans_lt (by norm_num))).2
  refine ⟨fun t ht => (hbound t ht).1, fun t ht => ?_⟩
  refine (hbound t ht).2.trans (Real.exp_le_exp.mpr ?_)
  rw [show (2 * V) * t ^ 2 / 2 = t ^ 2 * V by ring]
  exact div_le_self (by positivity) (by linarith only [h t ht])

end ProbabilityTheory
