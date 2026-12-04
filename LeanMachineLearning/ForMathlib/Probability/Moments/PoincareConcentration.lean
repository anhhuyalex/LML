/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.Variance
public import LeanMachineLearning.ForMathlib.Analysis.Complex.Exponential
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponential

/-!
# Exponential moments from a variance bound

Herbst's iteration converts a variance bound for exponentials of bounded truncations into a
centered exponential moment bound. The argument applies to a real random variable on any
probability space.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace ProbabilityTheory

private theorem le_exp_of_le_exp_mul_sq_half {M : ℝ → ℝ} {D C lam : ℝ}
    (hD : 0 ≤ D) (hM₀ : ∀ t, 0 ≤ M t)
    (hsmall : ∀ t, |t| * C ≤ 1 → M t ≤ Real.exp (t ^ 2 * C ^ 2))
    (hhalf : ∀ t, |t| ≤ |lam| → M t ≤ Real.exp (t ^ 2 * D) * M (t / 2) ^ 2) :
    M lam ≤ Real.exp (lam ^ 2 * (2 * D)) := by
  -- The error in the exponent is halved at each step.
  have hfinite (n : ℕ) (t : ℝ) (ht : |t| ≤ |lam|) (hs : |t| * C ≤ (2 : ℝ) ^ n) :
      M t ≤ Real.exp (t ^ 2 * (2 * D + C ^ 2 / 2 ^ n)) := by
    induction n generalizing t with
    | zero =>
      refine (hsmall t (by simpa using hs)).trans (Real.exp_le_exp.mpr ?_)
      simp only [pow_zero, div_one]
      gcongr
      linarith
    | succ n ih =>
      have ht' : |t / 2| ≤ |lam| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_nonneg t]
      have hs' : |t / 2| * C ≤ (2 : ℝ) ^ n := by
        rw [pow_succ] at hs
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div]
        exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hs
      calc
        M t ≤ Real.exp (t ^ 2 * D) * M (t / 2) ^ 2 := hhalf t ht
        _ ≤ Real.exp (t ^ 2 * D) * Real.exp ((t / 2) ^ 2 * (2 * D + C ^ 2 / 2 ^ n)) ^ 2 := by
          gcongr
          · exact hM₀ _
          · exact ih _ ht' hs'
        _ = _ := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, pow_succ (2 : ℝ) n]
          push_cast
          congr 1
          rw [div_mul_eq_div_div]
          ring
  have hgrow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hdec : Tendsto (fun n : ℕ => C ^ 2 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hgrow).const_mul (C ^ 2)
  have hlim : Tendsto (fun n : ℕ => Real.exp (lam ^ 2 * (2 * D + C ^ 2 / 2 ^ n))) atTop
      (𝓝 (Real.exp (lam ^ 2 * (2 * D)))) := by
    have h := (hdec.const_add (2 * D)).const_mul (lam ^ 2)
    have he : Tendsto (fun n : ℕ => Real.exp (lam ^ 2 * (2 * D + C ^ 2 / 2 ^ n))) atTop
        (𝓝 (Real.exp (lam ^ 2 * (2 * D + 0)))) := Real.continuous_exp.continuousAt.tendsto.comp h
    simpa only [add_zero] using he
  apply ge_of_tendsto hlim
  filter_upwards [(tendsto_atTop.mp hgrow) (|lam| * C)] with n hn using hfinite n _ le_rfl hn

private theorem integral_exp_mul_le_of_variance_exp_mul_le_of_integral_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEMeasurable X μ) (hmean : ∫ x, X x ∂μ = 0) {C V lam : ℝ}
    (hC : ∀ᵐ x ∂μ, |X x| ≤ C) (hV₀ : 0 ≤ V)
    (hV : ∀ c : ℝ, c ^ 2 * V < 1 → Var[fun x => Real.exp (c * X x); μ] ≤
      V * c ^ 2 * ∫ x, Real.exp (2 * c * X x) ∂μ) (hlam : lam ^ 2 * V < 4) :
    (∫ x, Real.exp (lam * X x) ∂μ) ≤ Real.exp (lam ^ 2 * V / (2 - lam ^ 2 * V / 2)) := by
  let M : ℝ → ℝ := fun t => ∫ x, Real.exp (t * X x) ∂μ
  let q := lam ^ 2 * V / 4
  set D := V / (4 * (1 - q)) with hDdef
  have hq : q < 1 := by dsimp [q]; linarith
  have hD : 0 ≤ D := div_nonneg hV₀ (by linarith)
  have hm (t : ℝ) : AEMeasurable (fun x => t * X x) μ := hX.const_mul t
  have habs (t : ℝ) : ∀ᵐ x ∂μ, |t * X x| ≤ |t| * C :=
    hC.mono fun x hx => by rw [abs_mul]; gcongr
  have hExp (t : ℝ) : Integrable (fun x => Real.exp (t * X x)) μ :=
    integrable_exp_of_ae_le (hm t) ((habs t).mono fun _ hx => (le_abs_self _).trans hx)
  have hSmall (t : ℝ) (ht : |t| * C ≤ 1) : M t ≤ Real.exp (t ^ 2 * C ^ 2) := by
    have hXi := Integrable.of_bound hX.aestronglyMeasurable C hC
    have hlin : Integrable (fun x => 1 + t * X x) μ := (integrable_const 1).add (hXi.const_mul t)
    have hquad : Integrable (fun x => 1 + t * X x + t ^ 2 * C ^ 2) μ :=
      hlin.add (integrable_const _)
    calc
      M t ≤ ∫ x, (1 + t * X x + t ^ 2 * C ^ 2) ∂μ := by
        apply integral_mono_ae (hExp t) hquad
        filter_upwards [habs t] with x hx
        have h := Real.exp_le_one_add_add_of_abs_le_one (hx.trans ht)
        have hs := sq_le_sq' (neg_le_of_abs_le hx) (le_of_abs_le hx)
        simp only [mul_pow, sq_abs] at hs h
        linarith [sq_nonneg (t * X x)]
      _ = 1 + t ^ 2 * C ^ 2 := by
        rw [integral_add hlin (integrable_const _),
          integral_add (integrable_const _) (hXi.const_mul t), integral_const_mul, hmean]
        simp
      _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (t ^ 2 * C ^ 2)
  have hHalf (t : ℝ) (ht : |t| ≤ |lam|) : M t ≤ Real.exp (t ^ 2 * D) * M (t / 2) ^ 2 := by
    have hq' : t ^ 2 * V / 4 ≤ q := by
      dsimp [q]
      have hs := sq_le_sq.mpr ht
      gcongr
    have htpos : 0 < 1 - t ^ 2 * V / 4 := by linarith
    have hi : MemLp (fun x => Real.exp (t / 2 * X x)) 2 μ := by
      refine (memLp_two_iff_integrable_sq (hm (t / 2)).exp.aestronglyMeasurable).2 ?_
      convert hExp t using 1
      ext x
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    have hh := hV (t / 2) (by nlinarith only [htpos])
    rw [variance_eq_sub hi] at hh
    simp only [Pi.pow_apply, ← Real.exp_nat_mul, Nat.cast_ofNat] at hh
    have hEq (x : Ω) : 2 * (t / 2 * X x) = t * X x := by ring
    rw [show 2 * (t / 2) = t by ring] at hh
    simp_rw [hEq] at hh
    have haux : M t ≤ (1 - t ^ 2 * V / 4)⁻¹ * M (t / 2) ^ 2 := by
      rw [← div_eq_inv_mul, le_div_iff₀ htpos]
      dsimp only [M]
      nlinarith only [hh]
    refine haux.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have hl := Real.one_sub_inv_le_log_of_pos htpos
    have hh' : (1 - t ^ 2 * V / 4)⁻¹ ≤ Real.exp (t ^ 2 * D) := by
      rw [← Real.exp_log (inv_pos.mpr htpos), Real.exp_le_exp, Real.log_inv]
      calc
        _ ≤ (1 - t ^ 2 * V / 4)⁻¹ - 1 := by linarith
        _ = (t ^ 2 * V / 4) / (1 - t ^ 2 * V / 4) := by
          apply (eq_div_iff htpos.ne').mpr
          rw [sub_mul, inv_mul_cancel₀ htpos.ne', one_mul]
          ring
        _ ≤ (t ^ 2 * V / 4) / (1 - q) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
        _ = _ := by rw [show D = V / 4 / (1 - q) by rw [hDdef, div_div]]; ring
    exact hh'
  have h := le_exp_of_le_exp_mul_sq_half hD
    (fun _ => integral_nonneg fun _ => (Real.exp_pos _).le) hSmall hHalf
  have hEq : lam ^ 2 * (2 * D) = lam ^ 2 * V / (2 - lam ^ 2 * V / 2) := by
    have hh : 2 - lam ^ 2 * V / 2 = 2 * (1 - q) := by dsimp [q]; ring
    rw [hh]
    rw [hDdef]
    simp only [← div_div]
    ring
  rwa [hEq] at h


private theorem integral_exp_mul_sub_integral_le_of_variance_exp_mul_le_of_ae_bounded
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEMeasurable X μ) {C V lam : ℝ}
    (hC : ∀ᵐ x ∂μ, |X x| ≤ C) (hV₀ : 0 ≤ V)
    (hV : ∀ c : ℝ, c ^ 2 * V < 1 → Var[fun x => Real.exp (c * X x); μ] ≤
      V * c ^ 2 * ∫ x, Real.exp (2 * c * X x) ∂μ) (hlam : lam ^ 2 * V < 4) :
    (∫ x, Real.exp (lam * (X x - ∫ y, X y ∂μ)) ∂μ) ≤
      Real.exp (lam ^ 2 * V / (2 - lam ^ 2 * V / 2)) := by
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
      rw [← Real.exp_nat_mul]
      push_cast
      congr 1
      ring]
  calc
    _ ≤ Real.exp (-(c * m)) ^ 2 * (V * c ^ 2 * ∫ x, Real.exp (2 * c * X x) ∂μ) :=
      mul_le_mul_of_nonneg_left (hV c hc) (sq_nonneg _)
    _ = _ := by ring


private theorem lintegral_le_of_tendsto_of_lintegral_le
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : Filter ι}
    [l.NeBot] [l.IsCountablyGenerated] {F : ι → Ω → ℝ≥0∞} {f : Ω → ℝ≥0∞} {B : ℝ≥0∞}
    (hm : ∀ n, AEMeasurable (F n) μ) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) l (𝓝 (f x)))
    (hb : ∀ n, ∫⁻ x, F n x ∂μ ≤ B) : ∫⁻ x, f x ∂μ ≤ B := by
  calc
    _ = ∫⁻ x, liminf (fun n => F n x) l ∂μ :=
      lintegral_congr_ae (hlim.mono fun _ hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ x, F n x ∂μ) l := lintegral_liminf_le' hm
    _ ≤ B := liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently

private theorem lintegral_exp_mul_sub_prod
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {g : Ω → ℝ} (hg : AEMeasurable g μ) (t : ℝ) :
    (∫⁻ z : Ω × Ω, ENNReal.ofReal (Real.exp (t * (g z.1 - g z.2))) ∂μ.prod μ) =
      (∫⁻ x, ENNReal.ofReal (Real.exp (t * g x)) ∂μ) *
        (∫⁻ x, ENNReal.ofReal (Real.exp (-(t * g x))) ∂μ) := by
  simp only [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact lintegral_prod_mul (hg.const_mul t).exp.ennreal_ofReal
    (hg.const_mul t).neg.exp.ennreal_ofReal

private theorem lintegral_exp_mul_prod_lintegral_exp_neg_le_of_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {X : Ω → ℝ} {Y : ℕ → Ω → ℝ} (hm : ∀ n, AEMeasurable (Y n) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => Y n x) atTop (𝓝 (X x)))
    {t : ℝ} {B : ℝ≥0∞}
    (hB : ∀ n, (∫⁻ x, ENNReal.ofReal (Real.exp (t * Y n x)) ∂μ) *
      (∫⁻ x, ENNReal.ofReal (Real.exp (-(t * Y n x))) ∂μ) ≤ B) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t * X x)) ∂μ) *
      (∫⁻ x, ENNReal.ofReal (Real.exp (-(t * X x))) ∂μ) ≤ B := by
  let F (n : ℕ) (z : Ω × Ω) := ENNReal.ofReal (Real.exp (t * (Y n z.1 - Y n z.2)))
  let f (z : Ω × Ω) := ENNReal.ofReal (Real.exp (t * (X z.1 - X z.2)))
  have hFm (n : ℕ) : AEMeasurable (F n) (μ.prod μ) := by
    have hfst : AEMeasurable (fun z : Ω × Ω => Y n z.1) (μ.prod μ) := (hm n).comp_fst
    have hsnd : AEMeasurable (fun z : Ω × Ω => Y n z.2) (μ.prod μ) := (hm n).comp_snd
    exact ((hfst.sub hsnd).const_mul t).exp.ennreal_ofReal
  have hFlim : ∀ᵐ z ∂μ.prod μ, Tendsto (fun n => F n z) atTop (𝓝 (f z)) := by
    have hfst := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hlim
    have hsnd := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hlim
    filter_upwards [hfst, hsnd] with z hz₁ hz₂
    have hc : Continuous fun s : ℝ => Real.exp (t * s) := by fun_prop
    exact ENNReal.tendsto_ofReal (hc.continuousAt.tendsto.comp (hz₁.sub hz₂))
  have hX : AEMeasurable X μ := aemeasurable_of_tendsto_metrizable_ae atTop hm hlim
  rw [← lintegral_exp_mul_sub_prod hX t]
  refine lintegral_le_of_tendsto_of_lintegral_le hFm hFlim fun n => ?_
  change (∫⁻ z : Ω × Ω, ENNReal.ofReal (Real.exp (t * (Y n z.1 - Y n z.2))) ∂μ.prod μ) ≤ B
  rw [lintegral_exp_mul_sub_prod (hm n) t]
  exact hB n

private theorem lintegral_exp_mul_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NeZero μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ) (t : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t * X x)) ∂μ) ≠ 0 := by
  intro h
  have hz := (lintegral_eq_zero_iff' (hX.const_mul t).exp.ennreal_ofReal).mp h
  obtain ⟨x, hx⟩ := hz.exists
  exact (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos (t * X x)))) hx

private theorem integrable_exp_mul_of_lintegral_exp_mul_prod_ne_top
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NeZero μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ) {t : ℝ}
    (h : (∫⁻ x, ENNReal.ofReal (Real.exp (t * X x)) ∂μ) *
      (∫⁻ x, ENNReal.ofReal (Real.exp (-(t * X x))) ∂μ) ≠ ⊤) :
    Integrable (fun x => Real.exp (t * X x)) μ ∧
      Integrable (fun x => Real.exp (-(t * X x))) μ := by
  have hp := (hX.const_mul t).exp
  have hn := (hX.const_mul t).neg.exp
  have hp₀ := lintegral_exp_mul_ne_zero hX t
  have hn₀ : (∫⁻ x, ENNReal.ofReal (Real.exp (-(t * X x))) ∂μ) ≠ 0 := by
    simpa only [neg_mul] using lintegral_exp_mul_ne_zero hX (-t)
  constructor
  · refine (lintegral_ofReal_ne_top_iff_integrable hp.aestronglyMeasurable
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).mp ?_
    intro ht
    exact h (by rw [ht, ENNReal.top_mul hn₀])
  · refine (lintegral_ofReal_ne_top_iff_integrable (by
      simpa only [Pi.neg_apply] using hn.aestronglyMeasurable)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).mp ?_
    intro ht
    exact h (by rw [ht, ENNReal.mul_top hp₀])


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

/-- **Herbst iteration from an exponential variance bound** (Talagrand, Vol. I, Section 3.4).
A variance bound with coefficient `V * c ^ 2` for the exponentials of the two-sided integer
truncations of `X` implies integrability and a centered exponential moment bound whenever
`lam ^ 2 * V < 4`. -/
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
  let T (n : ℕ) (x : Ω) := max (-(n : ℝ)) (min n (X x))
  let m (g : Ω → ℝ) := ∫ x, g x ∂μ
  let B (t : ℝ) := Real.exp (t ^ 2 * V / (2 - t ^ 2 * V / 2))
  have hV₀ : 0 ≤ V := nonneg_of_variance_exp_truncation_le hV
  have hTm (n : ℕ) : AEMeasurable (T n) μ := aemeasurable_const.max (aemeasurable_const.min hX)
  have hTn (n : ℕ) (x : Ω) : |T n x| ≤ n := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hn) (min_le_left _ _)⟩
  have hTx (n : ℕ) (x : Ω) : |T n x| ≤ |X x| := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    apply abs_le.mpr
    constructor
    · by_cases h : X x ≤ n
      · change -|X x| ≤ max (-(n : ℝ)) (min n (X x))
        rw [min_eq_right h]
        exact (neg_abs_le _).trans (le_max_right _ _)
      · exact (neg_nonpos.mpr (abs_nonneg _)).trans <|
          le_max_of_le_right (by simpa only [min_eq_left (le_of_not_ge h)] using hn)
    · exact max_le ((neg_nonpos.mpr hn).trans (abs_nonneg _))
        ((min_le_right _ _).trans (le_abs_self _))
  have hTlim (x : Ω) : Tendsto (fun n => T n x) atTop (𝓝 (X x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (⌈|X x|⌉₊)] with n hn
    have hh : |X x| ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    dsimp [T]
    rw [min_eq_right ((le_abs_self _).trans hh), max_eq_right (neg_le_of_abs_le hh)]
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
    have hbound (n : ℕ) :
        (∫⁻ x, ENNReal.ofReal (Real.exp (t * T n x)) ∂μ) *
          (∫⁻ x, ENNReal.ofReal (Real.exp (-(t * T n x))) ∂μ) ≤ ENNReal.ofReal (B t) ^ 2 := by
      have he (s : ℝ) (x : Ω) :
          Real.exp (s * T n x) = Real.exp (s * m (T n)) * Real.exp (s * (T n x - m (T n))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hn : (-t) ^ 2 * V < 4 := by simpa only [neg_sq] using ht
      have hi (u : ℝ) : Integrable (fun x => Real.exp (u * T n x)) μ := by
        simpa only [sub_zero] using hTexp n u 0
      simp_rw [← neg_mul, ← ofReal_integral_eq_lintegral_ofReal (hi t)
        (ae_of_all _ fun _ => (Real.exp_pos _).le),
        ← ofReal_integral_eq_lintegral_ofReal (hi (-t)) (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      have ht₀ : 0 ≤ ∫ x, Real.exp (t * T n x) ∂μ := integral_nonneg fun _ => (Real.exp_pos _).le
      rw [← ENNReal.ofReal_mul ht₀, ← ENNReal.ofReal_pow (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      simp_rw [he, integral_const_mul]
      rw [mul_mul_mul_comm, ← Real.exp_add, show t * m (T n) + -t * m (T n) = 0 by ring,
        Real.exp_zero, one_mul, pow_two]
      exact mul_le_mul (hcenter n t ht) (by simpa [B] using hcenter n (-t) hn)
        (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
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
  have hcent_int : Integrable (fun x => Real.exp (lam * (X x - m X))) μ := by
    have h := (hraw lam hlam).const_mul (Real.exp (-(lam * m X)))
    convert h using 1
    ext x
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨hXint, hcent_int, ?_⟩
  have hfatou : (∫⁻ x, ENNReal.ofReal (Real.exp (lam * (X x - m X))) ∂μ) ≤
      ENNReal.ofReal (B lam) := by
    refine lintegral_le_of_tendsto_of_lintegral_le (l := atTop)
      (fun n => (hTexp n lam (m (T n))).aemeasurable.ennreal_ofReal) ?_ ?_
    · refine ae_of_all _ fun x => ?_
      exact ENNReal.tendsto_ofReal
        (Real.continuous_exp.continuousAt.tendsto.comp (((hTlim x).sub hmlim).const_mul lam))
    · intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (hTexp n _ _)
        (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (hcenter n lam hlam)
  rw [← ofReal_integral_eq_lintegral_ofReal hcent_int (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hfatou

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
