/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Variance
public import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity

/-!
# The one-dimensional Brascamp--Lieb inequality

For a probability density proportional to `exp (-H)` on an open interval `s`, with `H'`
increasing at least as fast as a weight `w`, the variance of `f` is at most `∫ f'² / w`
(Talagrand, Eq. (3.158)). The proof writes the variance as half the integral of
`(f x - f y)²` over two copies, bounds `(f x - f y)²` by Cauchy--Schwarz, and exchanges the
integrals by Tonelli. The coefficient of `f' t² / w t` is computed from `q' = -H' q` and is at most
`q t`, with no boundary conditions.

## Main statements

* `memLp_and_variance_le_integral_sq_div_of_tilted`: the inequality with a weight `w`.
* `memLp_and_variance_le_integral_sq_div_of_hasDerivAt`: the book's form, `w = H''`.
* `memLp_and_variance_le_integral_sq_div_of_mul_sub_le`: the Poincaré form, `w = m` constant.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace MeasureTheory

/-- **Cauchy--Schwarz with a weight** in `ℝ≥0∞`, for `f` valued in any normed group: if `w > 0`
almost everywhere, `(∫ ‖f‖)² ≤ (∫ ‖f‖² / w) (∫ w)`. -/
theorem lintegral_enorm_sq_le_lintegral_norm_sq_div_mul_lintegral {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} {w : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, 0 < w x) :
    (∫⁻ x, ‖f x‖ₑ ∂μ) ^ 2 ≤
      (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / w x) ∂μ) * ∫⁻ x, ENNReal.ofReal (w x) ∂μ := by
  have hu : AEMeasurable (fun x => ENNReal.ofReal (‖f x‖ / √(w x))) μ :=
    ((hf.norm.aemeasurable.div hw.sqrt)).ennreal_ofReal
  have hv : AEMeasurable (fun x => ENNReal.ofReal (√(w x))) μ := hw.sqrt.ennreal_ofReal
  have h1 : ∀ᵐ x ∂μ, ‖f x‖ₑ =
      ENNReal.ofReal (‖f x‖ / √(w x)) * ENNReal.ofReal (√(w x)) := by
    filter_upwards [hw0] with x hx
    rw [← ENNReal.ofReal_mul (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)),
      div_mul_cancel₀ _ (Real.sqrt_pos.2 hx).ne', ofReal_norm]
  have h2 : ∀ᵐ x ∂μ, ENNReal.ofReal (‖f x‖ / √(w x)) ^ (2 : ℝ) =
      ENNReal.ofReal (‖f x‖ ^ 2 / w x) := by
    filter_upwards [hw0] with x hx
    rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      (by norm_num), Real.rpow_two, div_pow, Real.sq_sqrt hx.le]
  have h3' : ∀ᵐ x ∂μ, ENNReal.ofReal (√(w x)) ^ (2 : ℝ) = ENNReal.ofReal (w x) := by
    filter_upwards [hw0] with x hx
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
      Real.sq_sqrt hx.le]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hu hv
  rw [lintegral_congr_ae h1]
  have e1 : ∫⁻ x, ENNReal.ofReal (‖f x‖ / √(w x)) ^ (2 : ℝ) ∂μ =
      ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / w x) ∂μ := lintegral_congr_ae h2
  have e2 : ∫⁻ x, ENNReal.ofReal (√(w x)) ^ (2 : ℝ) ∂μ = ∫⁻ x, ENNReal.ofReal (w x) ∂μ :=
    lintegral_congr_ae h3'
  simp only [Pi.mul_apply, e1, e2] at hH
  calc _ ≤ ((∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / w x) ∂μ) ^ (1 / (2 : ℝ)) *
        (∫⁻ x, ENNReal.ofReal (w x) ∂μ) ^ (1 / (2 : ℝ))) ^ 2 := by gcongr
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ _), ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]
      norm_num

/-- **Cauchy--Schwarz with a weight** in `ℝ≥0∞`: if `w > 0` almost everywhere,
`(∫ ‖f‖)² ≤ (∫ f² / w) (∫ w)`. Real case of
`lintegral_enorm_sq_le_lintegral_norm_sq_div_mul_lintegral`. -/
theorem lintegral_enorm_sq_le_lintegral_div_mul_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f w : α → ℝ} (hf : AEMeasurable f μ) (hw : AEMeasurable w μ)
    (hw0 : ∀ᵐ x ∂μ, 0 < w x) :
    (∫⁻ x, ‖f x‖ₑ ∂μ) ^ 2 ≤
      (∫⁻ x, ENNReal.ofReal (f x ^ 2 / w x) ∂μ) * ∫⁻ x, ENNReal.ofReal (w x) ∂μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    lintegral_enorm_sq_le_lintegral_norm_sq_div_mul_lintegral hf.aestronglyMeasurable hw hw0

/-- The coefficient of `G t` in the Tonelli exchange. Suppose `q ≥ 0` is continuous on
`[α, β]` with `q' = -H' q` off a countable set and `H'` is monotone there. Then, for `t` in
`[α, β]`, `∫_{x > t} ∫_{y < t} (H' x - H' y) q x q y ≤ q t ∫ q`. The proof integrates
`H' q = -q'` on both sides of `t`. -/
private theorem lintegral_lintegral_ofReal_sub_mul_le {α β t : ℝ} {T : Set ℝ}
    (hT : T.Countable) {q H' : ℝ → ℝ}
    (hq0 : ∀ x ∈ Icc α β, 0 ≤ q x) (hqc : ContinuousOn q (Icc α β))
    (hqd : ∀ x ∈ Ioo α β \ T, HasDerivAt q (-(H' x * q x)) x)
    (hH' : MonotoneOn H' (Icc α β)) (ht : t ∈ Icc α β) :
    ∫⁻ x in Ioc t β, ∫⁻ y in Ico α t,
        ENNReal.ofReal (H' x - H' y) * (ENNReal.ofReal (q x) * ENNReal.ofReal (q y)) ≤
      ENNReal.ofReal (q t * ∫ x in Icc α β, q x) := by
  have hI : IntegrableOn (fun x => H' x * q x) (Icc α β) :=
    (hH'.integrableOn_isCompact isCompact_Icc).mul_continuousOn hqc isCompact_Icc
  have hqI : IntegrableOn q (Icc α β) := hqc.integrableOn_Icc
  have hFTC : ∀ a b, α ≤ a → a ≤ b → b ≤ β → ∫ x in a..b, H' x * q x = q a - q b := by
    intro a b ha hab hb
    have hsub : Icc a b ⊆ Icc α β := Icc_subset_Icc ha hb
    have hii : IntervalIntegrable (fun x => -(H' x * q x)) volume a b :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (hI.mono_set hsub)).neg
    have := integral_eq_of_hasDerivAt_off_countable_of_le q (fun x => -(H' x * q x)) hab hT
      (hqc.mono hsub) (fun x hx => hqd x ⟨Ioo_subset_Ioo ha hb hx.1, hx.2⟩) hii
    rw [intervalIntegral.integral_neg] at this
    linarith
  obtain ⟨ht1, ht2⟩ := ht
  have hαβ : α ≤ β := ht1.trans ht2
  set A : Set ℝ := Ioc t β with hA
  set B : Set ℝ := Ico α t with hB
  have hAI : A ⊆ Icc α β := fun x hx => ⟨ht1.trans hx.1.le, hx.2⟩
  have hBI : B ⊆ Icc α β := fun x hx => ⟨hx.1, hx.2.le.trans ht2⟩
  have hX : ∫ x in A, H' x * q x = q t - q β := by
    rw [hA, ← intervalIntegral.integral_of_le ht2]; exact hFTC t β ht1 ht2 le_rfl
  have hV : ∫ x in B, H' x * q x = q α - q t := by
    rw [hB, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht1]
    exact hFTC α t le_rfl ht1 ht2
  set Y : ℝ := ∫ y in B, q y with hY
  set U : ℝ := ∫ x in A, q x with hU
  have hY0 : 0 ≤ Y := setIntegral_nonneg measurableSet_Ico fun x hx => hq0 x (hBI hx)
  have hU0 : 0 ≤ U := setIntegral_nonneg measurableSet_Ioc fun x hx => hq0 x (hAI hx)
  have hYU : Y + U ≤ ∫ x in Icc α β, q x := by
    have hd : Disjoint B A := Set.disjoint_left.2 fun x hx hx' => absurd hx.2 (not_lt.2 hx'.1.le)
    rw [hY, hU, ← setIntegral_union hd measurableSet_Ioc (hqI.mono_set hBI) (hqI.mono_set hAI)]
    exact setIntegral_mono_set hqI (ae_restrict_of_forall_mem measurableSet_Icc hq0)
      (ae_of_all _ (Set.union_subset hBI hAI))
  have hHq : ∀ S ⊆ Icc α β, MeasurableSet S → IntegrableOn (fun x => H' x * q x) S :=
    fun S hS _ => hI.mono_set hS
  -- inner integral
  have hinner : ∀ x ∈ A, ∫⁻ y in B,
      ENNReal.ofReal (H' x - H' y) * (ENNReal.ofReal (q x) * ENNReal.ofReal (q y)) =
        ENNReal.ofReal (q x * (H' x * Y - (q α - q t))) ∧ 0 ≤ H' x * Y - (q α - q t) := by
    intro x hx
    have hnn : ∀ y ∈ B, 0 ≤ (H' x - H' y) * q y := fun y hy =>
      mul_nonneg (sub_nonneg.2 (hH' (hBI hy) (hAI hx) (hy.2.le.trans hx.1.le))) (hq0 y (hBI hy))
    have hint : IntegrableOn (fun y => (H' x - H' y) * q y) B := by
      have h1 : IntegrableOn (fun y => H' x * q y) B := (hqI.mono_set hBI).const_mul _
      have h2 : IntegrableOn (fun y => H' y * q y) B := hHq B hBI measurableSet_Ico
      exact Integrable.congr (h1.sub h2) (ae_of_all _ fun y => by simp only [Pi.sub_apply]; ring)
    have hval : ∫ y in B, (H' x - H' y) * q y = H' x * Y - (q α - q t) := by
      have h1 : ∀ y, (H' x - H' y) * q y = H' x * q y - H' y * q y := fun y => by ring
      simp_rw [h1]
      rw [integral_sub ((hqI.mono_set hBI).const_mul _) (hHq B hBI measurableSet_Ico),
        integral_const_mul, hV]
    have hnn' : 0 ≤ H' x * Y - (q α - q t) := by
      rw [← hval]; exact setIntegral_nonneg measurableSet_Ico hnn
    refine ⟨?_, hnn'⟩
    have e : ∀ y ∈ B, ENNReal.ofReal (H' x - H' y) * (ENNReal.ofReal (q x) * ENNReal.ofReal (q y)) =
        ENNReal.ofReal (q x) * ENNReal.ofReal ((H' x - H' y) * q y) := fun y hy => by
      rw [ENNReal.ofReal_mul (sub_nonneg.2 (hH' (hBI hy) (hAI hx) (hy.2.le.trans hx.1.le)))]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ico (fun y hy => e y hy),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ico hnn),
      hval, ← ENNReal.ofReal_mul (hq0 x (hAI hx))]
  have hout : IntegrableOn (fun x => q x * (H' x * Y - (q α - q t))) A := by
    have h1 : IntegrableOn (fun x => Y * (H' x * q x)) A :=
      (hHq A hAI measurableSet_Ioc).const_mul _
    have h2 : IntegrableOn (fun x => (q α - q t) * q x) A := (hqI.mono_set hAI).const_mul _
    exact Integrable.congr (h1.sub h2) (ae_of_all _ fun x => by simp only [Pi.sub_apply]; ring)
  have hval : ∫ x in A, q x * (H' x * Y - (q α - q t)) = Y * (q t - q β) - (q α - q t) * U := by
    have h1 : ∀ x, q x * (H' x * Y - (q α - q t)) = Y * (H' x * q x) - (q α - q t) * q x :=
      fun x => by ring
    simp_rw [h1]
    rw [integral_sub ((hHq A hAI measurableSet_Ioc).const_mul _) ((hqI.mono_set hAI).const_mul _),
      integral_const_mul, integral_const_mul, hX]
  rw [setLIntegral_congr_fun measurableSet_Ioc (fun x hx => (hinner x hx).1),
    ← ofReal_integral_eq_lintegral_ofReal hout
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
        mul_nonneg (hq0 x (hAI hx)) (hinner x hx).2),
    hval]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_nonneg (hq0 t ⟨ht1, ht2⟩) (sub_nonneg.2 hYU)
  nlinarith [mul_nonneg (hq0 β ⟨hαβ, le_rfl⟩) hY0, mul_nonneg (hq0 α ⟨le_rfl, hαβ⟩) hU0]

/-- Tonelli exchange: `t` moves outside, and the coefficient bound gives
`∫∫ (∫_{(y, x)} G) (H' x - H' y) q x q y ≤ (∫ q) ∫ G q` over `[α, β]`. Here `H'` is monotone
and `q`, `G` are measurable, so that all the integrands are measurable. -/
private theorem lintegral_lintegral_lintegral_Ioo_mul_le {α β : ℝ} {T : Set ℝ}
    (hT : T.Countable) {q H' : ℝ → ℝ} {G : ℝ → ℝ≥0∞}
    (hG : Measurable G) (hq : Measurable q) (hH' : Monotone H')
    (hq0 : ∀ x ∈ Icc α β, 0 ≤ q x) (hqc : ContinuousOn q (Icc α β))
    (hqd : ∀ x ∈ Ioo α β \ T, HasDerivAt q (-(H' x * q x)) x) :
    ∫⁻ x in Icc α β, ∫⁻ y in Icc α β, (∫⁻ t in Ioo y x, G t) *
        (ENNReal.ofReal (H' x - H' y) * (ENNReal.ofReal (q x) * ENNReal.ofReal (q y))) ≤
      ENNReal.ofReal (∫ x in Icc α β, q x) * ∫⁻ t in Icc α β, G t * ENNReal.ofReal (q t) := by
  set I : Set ℝ := Icc α β with hI
  have hHm : Measurable H' := hH'.measurable
  set K : ℝ → ℝ → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (H' x - H' y) * (ENNReal.ofReal (q x) * ENNReal.ofReal (q y)) with hK
  set Φ : ℝ → ℝ → ℝ → ℝ≥0∞ := fun x y t => if y < t ∧ t < x then G t * K x y else 0 with hΦ
  have hΦm : Measurable fun p : (ℝ × ℝ) × ℝ => Φ p.1.1 p.2 p.1.2 := by
    simp only [hΦ, hK]
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst) ).inter
        (measurableSet_lt (measurable_snd.comp measurable_fst) (measurable_fst.comp measurable_fst))
    · fun_prop
  have hKm : Measurable (Function.uncurry K) := by simp only [hK]; fun_prop
  have hKy : ∀ x, Measurable (K x) := fun x => hKm.comp measurable_prodMk_left
  -- Step A
  have hA : ∀ x ∈ I, ∀ y ∈ I, (∫⁻ t in Ioo y x, G t) * K x y = ∫⁻ t in I, Φ x y t := by
    intro x hx y hy
    have e : ∀ t, Φ x y t = (Ioo y x).indicator (fun t => G t * K x y) t := fun t => by
      simp only [hΦ, indicator, mem_Ioo]
    simp_rw [e]
    have hsub : Ioo y x ∩ I = Ioo y x :=
      inter_eq_left.2 (Ioo_subset_Icc_self.trans (Icc_subset_Icc hy.1 hx.2))
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      hsub, lintegral_mul_const _ hG]
  -- Step B, C, D
  have hB : ∫⁻ x in I, ∫⁻ y in I, (∫⁻ t in Ioo y x, G t) * K x y =
      ∫⁻ t in I, ∫⁻ x in I, ∫⁻ y in I, Φ x y t := by
    calc ∫⁻ x in I, ∫⁻ y in I, (∫⁻ t in Ioo y x, G t) * K x y
        = ∫⁻ x in I, ∫⁻ y in I, ∫⁻ t in I, Φ x y t := by
          refine setLIntegral_congr_fun measurableSet_Icc fun x hx => ?_
          exact setLIntegral_congr_fun measurableSet_Icc fun y hy => hA x hx y hy
      _ = ∫⁻ x in I, ∫⁻ t in I, ∫⁻ y in I, Φ x y t := by
          refine lintegral_congr fun x => ?_
          refine lintegral_lintegral_swap ?_
          have : Measurable (Function.uncurry fun y t => Φ x y t) :=
            hΦm.comp (by fun_prop : Measurable fun p : ℝ × ℝ => ((x, p.2), p.1))
          exact this.aemeasurable
      _ = ∫⁻ t in I, ∫⁻ x in I, ∫⁻ y in I, Φ x y t := by
          refine lintegral_lintegral_swap ?_
          have : Measurable (Function.uncurry fun x t => ∫⁻ y in I, Φ x y t) :=
            Measurable.lintegral_prod_right' (f := fun p : (ℝ × ℝ) × ℝ => Φ p.1.1 p.2 p.1.2) hΦm
          exact this.aemeasurable
  -- Step E
  have hE : ∀ t ∈ I, ∫⁻ x in I, ∫⁻ y in I, Φ x y t ≤
      G t * ENNReal.ofReal (q t * ∫ x in I, q x) := by
    intro t ht
    have hpt : ∀ x ∈ I, ∫⁻ y in I, Φ x y t =
        (Ioc t β).indicator (fun x => G t * ∫⁻ y in Ico α t, K x y) x := by
      intro x hx
      by_cases h : t < x
      · rw [indicator_of_mem (show x ∈ Ioc t β from ⟨h, hx.2⟩)]
        have e : ∀ y, Φ x y t = (Iio t).indicator (fun y => G t * K x y) y := by
          intro y; simp only [hΦ, indicator, mem_Iio, h, and_true]
        simp_rw [e]
        have hsub : Iio t ∩ I = Ico α t := by
          ext y; simp only [mem_inter_iff, mem_Iio, hI, mem_Icc, mem_Ico]
          constructor
          · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.le.trans ht.2⟩
        rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          hsub, lintegral_const_mul _ (hKy x)]
      · rw [indicator_of_notMem (show x ∉ Ioc t β from fun hh => h hh.1)]
        simp [hΦ, h]
    have hsub : Ioc t β ∩ I = Ioc t β := inter_eq_left.2 fun x hx => ⟨ht.1.trans hx.1.le, hx.2⟩
    calc ∫⁻ x in I, ∫⁻ y in I, Φ x y t
        = ∫⁻ x in I, (Ioc t β).indicator (fun x => G t * ∫⁻ y in Ico α t, K x y) x :=
          setLIntegral_congr_fun measurableSet_Icc hpt
      _ = ∫⁻ x in Ioc t β, G t * ∫⁻ y in Ico α t, K x y := by
          rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            hsub]
      _ = G t * ∫⁻ x in Ioc t β, ∫⁻ y in Ico α t, K x y :=
          lintegral_const_mul _ hKm.lintegral_prod_right'
      _ ≤ G t * ENNReal.ofReal (q t * ∫ x in I, q x) := by
          gcongr
          exact lintegral_lintegral_ofReal_sub_mul_le hT hq0 hqc hqd (hH'.monotoneOn _) ht
  rw [hB]
  calc ∫⁻ t in I, ∫⁻ x in I, ∫⁻ y in I, Φ x y t
      ≤ ∫⁻ t in I, ENNReal.ofReal (∫ x in I, q x) * (G t * ENNReal.ofReal (q t)) := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => (hE t ht).trans_eq ?_
        rw [ENNReal.ofReal_mul (hq0 t ht)]
        ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Symmetrization: a symmetric kernel `Δ` bounded for `y ≤ x` by `(∫_{(y, x)} G) (H' x - H' y)`
has `∫∫ Δ q q ≤ 2 (∫ q) ∫ G q` over `[α, β]`. This version assumes global measurability and
monotonicity, which the public version below removes by clamping to `[α, β]`. -/
private theorem lintegral_lintegral_le_mul_of_measurable {α β : ℝ} {T : Set ℝ}
    (hT : T.Countable) {q H' : ℝ → ℝ} {G : ℝ → ℝ≥0∞}
    (hG : Measurable G) (hq : Measurable q) (hH' : Monotone H')
    (hq0 : ∀ x ∈ Icc α β, 0 ≤ q x) (hqc : ContinuousOn q (Icc α β))
    (hqd : ∀ x ∈ Ioo α β \ T, HasDerivAt q (-(H' x * q x)) x) {Δ : ℝ → ℝ → ℝ≥0∞}
    (hΔs : ∀ x y, Δ x y = Δ y x)
    (hΔ : ∀ y ∈ Icc α β, ∀ x ∈ Icc α β, y ≤ x →
      Δ x y ≤ (∫⁻ t in Ioo y x, G t) * ENNReal.ofReal (H' x - H' y)) :
    ∫⁻ x in Icc α β, ∫⁻ y in Icc α β, Δ x y * (ENNReal.ofReal (q x) * ENNReal.ofReal (q y)) ≤
      2 * ENNReal.ofReal (∫ x in Icc α β, q x) * ∫⁻ t in Icc α β, G t * ENNReal.ofReal (q t) := by
  set I : Set ℝ := Icc α β with hI
  have hHm : Measurable H' := hH'.measurable
  set J : ℝ → ℝ → ℝ≥0∞ := fun x y => (∫⁻ t in Ioo y x, G t) *
    (ENNReal.ofReal (H' x - H' y) * (ENNReal.ofReal (q x) * ENNReal.ofReal (q y))) with hJ
  have hint : Measurable fun p : ℝ × ℝ => ∫⁻ t in Ioo p.2 p.1, G t := by
    have e : ∀ p : ℝ × ℝ, ∫⁻ t in Ioo p.2 p.1, G t =
        ∫⁻ t, if p.2 < t ∧ t < p.1 then G t else 0 := fun p => by
      rw [← lintegral_indicator measurableSet_Ioo]; simp [indicator]
    simp_rw [e]
    refine Measurable.lintegral_prod_right'
      (f := fun r : (ℝ × ℝ) × ℝ => if r.1.2 < r.2 ∧ r.2 < r.1.1 then G r.2 else 0) ?_
    refine Measurable.ite ?_ (hG.comp measurable_snd) measurable_const
    exact (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
  have hJm : Measurable (Function.uncurry J) := by simp only [hJ]; fun_prop
  have hpt : ∀ x ∈ I, ∀ y ∈ I, Δ x y * (ENNReal.ofReal (q x) * ENNReal.ofReal (q y)) ≤
      J x y + J y x := by
    intro x hx y hy
    rcases le_total y x with h | h
    · calc _ ≤ ((∫⁻ t in Ioo y x, G t) * ENNReal.ofReal (H' x - H' y)) *
            (ENNReal.ofReal (q x) * ENNReal.ofReal (q y)) := by gcongr; exact hΔ y hy x hx h
        _ = J x y := by simp only [hJ]; ring
        _ ≤ _ := le_self_add
    · calc _ ≤ ((∫⁻ t in Ioo x y, G t) * ENNReal.ofReal (H' y - H' x)) *
            (ENNReal.ofReal (q y) * ENNReal.ofReal (q x)) := by
            rw [hΔs x y, mul_comm (ENNReal.ofReal (q x))]; gcongr; exact hΔ x hx y hy h
        _ = J y x := by simp only [hJ]; ring
        _ ≤ _ := le_add_self
  have hswap : ∫⁻ x in I, ∫⁻ y in I, J y x = ∫⁻ x in I, ∫⁻ y in I, J x y := by
    rw [lintegral_lintegral_swap]
    exact (hJm.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.2, p.1))).aemeasurable
  have hT1 := lintegral_lintegral_lintegral_Ioo_mul_le hT hG hq hH' hq0 hqc hqd
  calc _ ≤ ∫⁻ x in I, ∫⁻ y in I, (J x y + J y x) :=
        setLIntegral_mono' measurableSet_Icc fun x hx =>
          setLIntegral_mono' measurableSet_Icc fun y hy => hpt x hx y hy
    _ = ∫⁻ x in I, ((∫⁻ y in I, J x y) + ∫⁻ y in I, J y x) :=
        lintegral_congr fun x => lintegral_add_left (hJm.comp measurable_prodMk_left) _
    _ = (∫⁻ x in I, ∫⁻ y in I, J x y) + ∫⁻ x in I, ∫⁻ y in I, J y x :=
        lintegral_add_left hJm.lintegral_prod_right' _
    _ ≤ 2 * ENNReal.ofReal (∫ x in I, q x) * ∫⁻ t in I, G t * ENNReal.ofReal (q t) := by
        rw [hswap, ← two_mul, mul_assoc]
        gcongr

/-- If a nonnegative double integral over `K n × K n` is at most `B` for every `n` along a
monotone exhaustion `K` of `s`, then so is the double integral over `s × s`. -/
theorem lintegral_lintegral_le_of_forall_le_of_monotone {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {s : Set α} {K : ℕ → Set α} (hK : Monotone K)
    (hKs : ⋃ n, K n = s) {F : α → α → ℝ≥0∞}
    (hF : AEMeasurable (Function.uncurry F) ((μ.restrict s).prod (μ.restrict s))) {B : ℝ≥0∞}
    (h : ∀ n, ∫⁻ x in K n, ∫⁻ y in K n, F x y ∂μ ∂μ ≤ B) :
    ∫⁻ x in s, ∫⁻ y in s, F x y ∂μ ∂μ ≤ B := by
  set g : ℕ → α → ℝ≥0∞ := fun n x => ∫⁻ y in K n, F x y ∂μ with hg
  have hgmono : ∀ x, Monotone fun n => g n x := fun x n m hnm =>
    lintegral_mono_set (hK hnm)
  have hKs' : ∀ n, K n ⊆ s := fun n => hKs ▸ subset_iUnion K n
  have hgm : ∀ n, AEMeasurable (g n) (μ.restrict s) := fun n => by
    have : AEMeasurable (Function.uncurry F) ((μ.restrict s).prod (μ.restrict (K n))) :=
      hF.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono (hKs' n) le_rfl))
    exact this.lintegral_prod_right'
  have hinner : ∀ x, ∫⁻ y in s, F x y ∂μ = ⨆ n, g n x := fun x => by
    rw [← hKs]; exact setLIntegral_iUnion_of_directed (F x) hK.directed_le
  calc ∫⁻ x in s, ∫⁻ y in s, F x y ∂μ ∂μ = ∫⁻ x in s, ⨆ n, g n x ∂μ := by simp_rw [hinner]
    _ = ⨆ n, ∫⁻ x in s, g n x ∂μ :=
        lintegral_iSup' hgm (ae_of_all _ fun x => hgmono x)
    _ ≤ B := by
        refine iSup_le fun n => ?_
        rw [← hKs]
        rw [setLIntegral_iUnion_of_directed (g n) hK.directed_le]
        refine iSup_le fun m => ?_
        calc ∫⁻ x in K m, g n x ∂μ ≤ ∫⁻ x in K (max n m), g (max n m) x ∂μ :=
              (lintegral_mono_set (hK (le_max_right n m))).trans
                (lintegral_mono fun x => hgmono x (le_max_left n m))
          _ ≤ B := h _

/-- An open convex subset of `ℝ` is the union of a monotone sequence of compact intervals. -/
theorem exists_monotone_Icc_iUnion_eq {s : Set ℝ} (hs : IsOpen s) (hc : Convex ℝ s) :
    ∃ a b : ℕ → ℝ, Monotone (fun n => Icc (a n) (b n)) ∧ (∀ n, Icc (a n) (b n) ⊆ s) ∧
      ⋃ n, Icc (a n) (b n) = s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 1, fun _ => 0, fun _ _ _ => le_rfl, fun n => by simp, by simp⟩
  have : Nonempty s := hne.to_subtype
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq s
  have hoc : s.OrdConnected := hc.ordConnected
  let a : ℕ → ℝ := fun n => (Finset.range (n + 1)).inf' ⟨0, by simp⟩ fun k => (u k : ℝ)
  let b : ℕ → ℝ := fun n => (Finset.range (n + 1)).sup' ⟨0, by simp⟩ fun k => (u k : ℝ)
  have ha : ∀ n, a n ∈ s := fun n => by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' (⟨0, by simp⟩ : (Finset.range (n + 1)).Nonempty)
      fun k => (u k : ℝ)
    rw [show a n = (u k : ℝ) from hk]; exact (u k).property
  have hb : ∀ n, b n ∈ s := fun n => by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' (⟨0, by simp⟩ : (Finset.range (n + 1)).Nonempty)
      fun k => (u k : ℝ)
    rw [show b n = (u k : ℝ) from hk]; exact (u k).property
  have hai : ∀ n k, k ≤ n → a n ≤ u k := fun n k hk =>
    Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have hbi : ∀ n k, k ≤ n → (u k : ℝ) ≤ b n := fun n k hk =>
    Finset.le_sup' (fun k => (u k : ℝ)) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  refine ⟨a, b, fun n m hnm => Icc_subset_Icc ?_ ?_, fun n => hoc.out (ha n) (hb n), ?_⟩
  · exact Finset.inf'_mono _ (Finset.range_mono (Nat.succ_le_succ hnm)) _
  · exact Finset.sup'_mono _ (Finset.range_mono (Nat.succ_le_succ hnm)) _
  refine subset_antisymm (iUnion_subset fun n => hoc.out (ha n) (hb n)) fun x hx => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hs x hx
  have hl : ∃ k, (u k : ℝ) ∈ Ioo (x - ε) x := by
    have hmem : x - ε / 2 ∈ s := hball (by simp [abs_of_pos hε]; linarith)
    exact hu.exists_mem_open (isOpen_Ioo.preimage continuous_subtypeVal)
      ⟨⟨x - ε / 2, hmem⟩, by constructor <;> simp <;> linarith⟩
  have hr : ∃ k, (u k : ℝ) ∈ Ioo x (x + ε) := by
    have hmem : x + ε / 2 ∈ s := hball (by simp [abs_of_pos hε]; linarith)
    exact hu.exists_mem_open (isOpen_Ioo.preimage continuous_subtypeVal)
      ⟨⟨x + ε / 2, hmem⟩, by constructor <;> simp <;> linarith⟩
  obtain ⟨k, hk⟩ := hl
  obtain ⟨m, hm⟩ := hr
  exact mem_iUnion.2 ⟨max k m, (hai _ k (le_max_left _ _)).trans hk.2.le,
    hm.1.le.trans (hbi _ m (le_max_right _ _))⟩

/-- The compact-interval estimate: if `q` is continuous and nonnegative on `[α, β]` with
`q' = -H' q` off a countable set, `H'` is monotone there, and a symmetric kernel `Δ` is bounded by
`(∫_{(y, x)} G) (H' x - H' y)` for `y ≤ x`, then
`∫∫ Δ q q ≤ 2 (∫ q) ∫ G q` over `[α, β]`. -/
theorem lintegral_lintegral_le_of_le_lintegral_Ioo_mul {α β : ℝ} {T : Set ℝ} (hT : T.Countable)
    {q H' : ℝ → ℝ} {G : ℝ → ℝ≥0∞} {Δ : ℝ → ℝ → ℝ≥0∞} (hG : Measurable G)
    (hq0 : ∀ x ∈ Icc α β, 0 ≤ q x) (hqc : ContinuousOn q (Icc α β))
    (hqd : ∀ x ∈ Ioo α β \ T, HasDerivAt q (-(H' x * q x)) x)
    (hH' : MonotoneOn H' (Icc α β)) (hΔs : ∀ x y, Δ x y = Δ y x)
    (hΔ : ∀ y ∈ Icc α β, ∀ x ∈ Icc α β, y ≤ x →
      Δ x y ≤ (∫⁻ t in Ioo y x, G t) * ENNReal.ofReal (H' x - H' y)) :
    ∫⁻ x in Icc α β, ∫⁻ y in Icc α β, Δ x y * (ENNReal.ofReal (q x) * ENNReal.ofReal (q y)) ≤
      2 * ENNReal.ofReal (∫ x in Icc α β, q x) * ∫⁻ t in Icc α β, G t * ENNReal.ofReal (q t) := by
  rcases lt_or_ge β α with hβα | hαβ
  · simp [Icc_eq_empty (not_le.2 hβα)]
  set c : ℝ → ℝ := fun x => max α (min x β) with hc
  have hcc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hcmem : ∀ x, c x ∈ Icc α β := fun x => ⟨le_max_left _ _, max_le hαβ (min_le_right _ _)⟩
  have hcid : ∀ x ∈ Icc α β, c x = x := fun x hx => by
    simp [hc, min_eq_left hx.2, max_eq_right hx.1]
  have hcmono : Monotone c := fun x y h => max_le_max le_rfl (min_le_min h le_rfl)
  have hq'c : Continuous (q ∘ c) := hqc.comp_continuous hcc hcmem
  have hmono : Monotone (H' ∘ c) := fun x y h => hH' (hcmem x) (hcmem y) (hcmono h)
  have key := lintegral_lintegral_le_mul_of_measurable (α := α) (β := β) hT (q := q ∘ c)
    (H' := H' ∘ c) hG hq'c.measurable hmono (fun x hx => by simpa [hcid x hx] using hq0 x hx)
    hq'c.continuousOn (fun x hx => by
      have hev : (q ∘ c) =ᶠ[nhds x] q :=
        Filter.eventually_of_mem (Icc_mem_nhds hx.1.1 hx.1.2) fun y hy => by
          simp [hcid y hy]
      have hx' : x ∈ Icc α β := Ioo_subset_Icc_self hx.1
      simpa [hcid x hx'] using (hqd x hx).congr_of_eventuallyEq hev)
    hΔs (fun y hy x hx hyx => by simpa [hcid x hx, hcid y hy] using hΔ y hy x hx hyx)
  have e1 : ∀ x ∈ Icc α β, ENNReal.ofReal ((q ∘ c) x) = ENNReal.ofReal (q x) := fun x hx => by
    simp [hcid x hx]
  have e2 : ∫ x in Icc α β, (q ∘ c) x = ∫ x in Icc α β, q x :=
    setIntegral_congr_fun measurableSet_Icc fun x hx => by simp [hcid x hx]
  have e3 : ∫⁻ x in Icc α β, ∫⁻ y in Icc α β,
      Δ x y * (ENNReal.ofReal ((q ∘ c) x) * ENNReal.ofReal ((q ∘ c) y)) =
      ∫⁻ x in Icc α β, ∫⁻ y in Icc α β,
        Δ x y * (ENNReal.ofReal (q x) * ENNReal.ofReal (q y)) :=
    setLIntegral_congr_fun measurableSet_Icc fun x hx =>
      setLIntegral_congr_fun measurableSet_Icc fun y hy => by rw [e1 x hx, e1 y hy]
  have e4 : ∫⁻ t in Icc α β, G t * ENNReal.ofReal ((q ∘ c) t) =
      ∫⁻ t in Icc α β, G t * ENNReal.ofReal (q t) :=
    setLIntegral_congr_fun measurableSet_Icc fun t ht => by rw [e1 t ht]
  rwa [e2, e3, e4] at key

/-- Cauchy--Schwarz with a weight: if `∫_{y}^{x} w ≤ D` then
`(∫_y^x f')^2 ≤ (∫_{(y, x)} f'^2 / w) D` in `ℝ≥0∞`. -/
theorem ofReal_sq_intervalIntegral_le_lintegral_mul {y x D : ℝ} {f' w : ℝ → ℝ} (hyx : y ≤ x)
    (hf' : AEMeasurable f' (volume.restrict (Ioo y x)))
    (hw : AEMeasurable w (volume.restrict (Ioo y x)))
    (hw0 : ∀ᵐ t ∂volume.restrict (Ioo y x), 0 < w t) (hwi : IntervalIntegrable w volume y x)
    (hD : ∫ t in y..x, w t ≤ D) :
    ENNReal.ofReal ((∫ t in y..x, f' t) ^ 2) ≤
      (∫⁻ t in Ioo y x, ENNReal.ofReal (f' t ^ 2 / w t)) * ENNReal.ofReal D := by
  have hcs := lintegral_enorm_sq_le_lintegral_div_mul_lintegral hf' hw hw0
  have hwint : IntegrableOn w (Ioo y x) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hyx).1 hwi)
  have hwl : ∫⁻ t in Ioo y x, ENNReal.ofReal (w t) ≤ ENNReal.ofReal D := by
    rw [← ofReal_integral_eq_lintegral_ofReal hwint (hw0.mono fun _ h => h.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rwa [intervalIntegral.integral_of_le hyx, integral_Ioc_eq_integral_Ioo] at hD
  have h1 : ENNReal.ofReal ((∫ t in y..x, f' t) ^ 2) ≤
      (∫⁻ t in Ioo y x, ‖f' t‖ₑ) ^ 2 := by
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
    gcongr
    rw [intervalIntegral.integral_of_le hyx, integral_Ioc_eq_integral_Ioo,
      ← Real.eNorm_eq_ofReal_abs]
    exact eNorm_integral_le_lintegral_eNorm f'
  exact h1.trans (hcs.trans (by gcongr))

/-- If `∫_{(y, x)} f'^2 / w < ∞` and `w` is interval integrable and positive, then `f'` is
interval integrable. -/
theorem intervalIntegrable_of_lintegral_div_lt_top {y x : ℝ} {f' w : ℝ → ℝ} (hyx : y ≤ x)
    (hf' : AEStronglyMeasurable f' (volume.restrict (Ioo y x)))
    (hw : AEMeasurable w (volume.restrict (Ioo y x)))
    (hw0 : ∀ᵐ t ∂volume.restrict (Ioo y x), 0 < w t) (hwi : IntervalIntegrable w volume y x)
    (hg : ∫⁻ t in Ioo y x, ENNReal.ofReal (f' t ^ 2 / w t) < ∞) :
    IntervalIntegrable f' volume y x := by
  have hcs := lintegral_enorm_sq_le_lintegral_div_mul_lintegral hf'.aemeasurable hw hw0
  have hwint : IntegrableOn w (Ioo y x) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hyx).1 hwi)
  have hwl : ∫⁻ t in Ioo y x, ENNReal.ofReal (w t) < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hwint (hw0.mono fun _ h => h.le)]
    exact ENNReal.ofReal_lt_top
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hyx).2 ⟨hf', ?_⟩
  have h2 : (∫⁻ t in Ioo y x, ‖f' t‖ₑ) ^ 2 < ∞ :=
    hcs.trans_lt (ENNReal.mul_lt_top hg hwl)
  exact (ENNReal.pow_lt_top_iff.1 h2).resolve_right (by norm_num)

/-- On a compact set where `q` is continuous and positive, finiteness of `∫ G q` gives finiteness
of `∫ G`. Valid for any measure on a Hausdorff space with measurable open sets. -/
theorem lintegral_lt_top_of_lintegral_mul_lt_top {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X] {μ : Measure X}
    {K : Set X} {q : X → ℝ} {G : X → ℝ≥0∞}
    (hK : IsCompact K) (hqc : ContinuousOn q K) (hq : ∀ x ∈ K, 0 < q x)
    (h : ∫⁻ t in K, G t * ENNReal.ofReal (q t) ∂μ < ∞) : ∫⁻ t in K, G t ∂μ < ∞ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hqc
  have h1 : ENNReal.ofReal (q x₀) * ∫⁻ t in K, G t ∂μ ≤
      ∫⁻ t in K, G t * ENNReal.ofReal (q t) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hK.measurableSet fun t ht => ?_
    rw [mul_comm]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hmin ht)) _
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  rw [hcon, ENNReal.mul_top (ENNReal.ofReal_pos.2 (hq x₀ hx₀)).ne'] at h1
  exact absurd h (not_lt.2 h1)

/-- **One-dimensional Brascamp--Lieb inequality** (Talagrand, Eq. (3.158)). Let `s` be an open
interval, `exp (-H)` integrable on `s` with `H` continuous and differentiable off a countable
set, and `w > 0` a weight with `∫_y^x w ≤ H' x - H' y` for `y ≤ x` in `s`. If `f` is a primitive of
`f'` and `f'^2 / w` is integrable for the probability measure with density proportional to
`exp (-H)` on `s`, then `f` is square integrable and
`Var f ≤ ∫ f'^2 / w`. For `w = H''` this is the book's form. -/
theorem memLp_and_variance_le_integral_sq_div_of_tilted
    {s : Set ℝ} (hs : IsOpen s) (hc : Convex ℝ s) {H H' w f f' : ℝ → ℝ} {T : Set ℝ}
    (hT : T.Countable) (hHc : ContinuousOn H s) (hH : ∀ x ∈ s \ T, HasDerivAt H (H' x) x)
    (hw : ∀ᵐ x ∂volume.restrict s, 0 < w x) (hwi : LocallyIntegrableOn w s)
    (hinc : ∀ y ∈ s, ∀ x ∈ s, y ≤ x → ∫ t in y..x, w t ≤ H' x - H' y)
    (hf'm : AEStronglyMeasurable f' (volume.restrict s))
    (hf : ∀ y ∈ s, ∀ x ∈ s, ∫ t in y..x, f' t = f x - f y)
    (hZ : IntegrableOn (fun x => Real.exp (-H x)) s)
    (hg : Integrable (fun x => f' x ^ 2 / w x) ((volume.restrict s).tilted fun x => -H x)) :
    MemLp f 2 ((volume.restrict s).tilted fun x => -H x) ∧
      Var[f; (volume.restrict s).tilted fun x => -H x] ≤
        ∫ x, f' x ^ 2 / w x ∂((volume.restrict s).tilted fun x => -H x) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  set ν : Measure ℝ := volume.restrict s with hν
  have hν0 : NeZero ν :=
    ⟨by rw [hν, Ne, Measure.restrict_eq_zero]; exact (hs.measure_pos volume hne).ne'⟩
  have hZ' : Integrable (fun x => Real.exp (-H x)) ν := hZ
  have : IsProbabilityMeasure (ν.tilted fun x => -H x) := isProbabilityMeasure_tilted hZ'
  set Z : ℝ := ∫ x, Real.exp (-H x) ∂ν with hZdef
  have hZpos : 0 < Z := integral_exp_pos hZ'
  set Q : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-H x)) with hQ
  set c : ℝ≥0∞ := ENNReal.ofReal Z with hc'
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 hZpos).ne'
  have hμeq : ν.tilted (fun x => -H x) = ν.withDensity fun x => c⁻¹ * Q x := by
    rw [Measure.tilted]
    congr 1
    funext x
    rw [ENNReal.ofReal_div_of_pos hZpos, ENNReal.div_eq_inv_mul]
  have hprob : IsProbabilityMeasure (ν.withDensity fun x => c⁻¹ * Q x) := by
    rw [← hμeq]; infer_instance
  rw [hμeq] at hg ⊢
  set μ : Measure ℝ := ν.withDensity fun x => c⁻¹ * Q x with hμ
  have hwm : AEMeasurable w ν := hwi.aestronglyMeasurable.aemeasurable
  set G : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (f' x ^ 2 / w x) with hG
  have hGm : AEMeasurable G ν :=
    ((hf'm.aemeasurable.pow_const 2).div hwm).ennreal_ofReal
  have hqc : ContinuousOn (fun x => Real.exp (-H x)) s :=
    Real.continuous_exp.comp_continuousOn hHc.neg
  have hQm : AEMeasurable Q ν := (hqc.aemeasurable hs.measurableSet).ennreal_ofReal
  have hGμ : ∫⁻ t, G t ∂μ < ∞ := hg.lintegral_lt_top
  have hGQ : ∫⁻ t, G t * Q t ∂ν < ∞ := by
    have h1 := lintegral_withDensity_const_mul (a := c⁻¹) hQm hGm
    have h2 : ∫⁻ t, G t * Q t ∂ν = c * ∫⁻ t, G t ∂μ := by
      rw [hμ, h1, ← mul_assoc, ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
    rw [h2]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hGμ
  obtain ⟨a, b, hmono, hsub, hU⟩ := exists_monotone_Icc_iUnion_eq hs hc
  have hint : ∀ n, a n ≤ b n → IntervalIntegrable f' volume (a n) (b n) := by
    intro n hab
    have hIoo : Ioo (a n) (b n) ⊆ s := Ioo_subset_Icc_self.trans (hsub n)
    have hwiK : IntervalIntegrable w volume (a n) (b n) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
        (hwi.integrableOn_compact_subset (hsub n) isCompact_Icc)
    have hfin : ∫⁻ t in Ioo (a n) (b n), G t < ∞ := by
      refine lt_of_le_of_lt (lintegral_mono_set Ioo_subset_Icc_self) ?_
      refine lintegral_lt_top_of_lintegral_mul_lt_top isCompact_Icc
        (hqc.mono (hsub n)) (fun x _ => Real.exp_pos _) ?_
      exact lt_of_le_of_lt (lintegral_mono_set (hsub n)) hGQ
    exact intervalIntegrable_of_lintegral_div_lt_top hab
      (hf'm.mono_measure (Measure.restrict_mono hIoo le_rfl))
      (hwm.mono_measure (Measure.restrict_mono hIoo le_rfl))
      (ae_restrict_of_ae_restrict_of_subset hIoo hw) hwiK hfin
  have hcont : ∀ n, ContinuousOn f (Icc (a n) (b n)) := by
    intro n
    by_cases hab : a n ≤ b n
    · have hprim : ContinuousOn (fun x => ∫ t in a n..x, f' t) (Icc (a n) (b n)) := by
        have := intervalIntegral.continuousOn_primitive_interval' (hint n hab)
          (a := a n) (by simp [hab])
        rwa [uIcc_of_le hab] at this
      refine ((continuousOn_const (c := f (a n))).add hprim).congr fun x hx => ?_
      have := hf (a n) (hsub n ⟨le_rfl, hab⟩) x (hsub n hx)
      change f x = f (a n) + ∫ t in a n..x, f' t
      linarith
    · rw [Icc_eq_empty hab]
      exact continuousOn_empty _
  have hfm : AEMeasurable f ν := by
    have : AEMeasurable f (volume.restrict (⋃ n, Icc (a n) (b n))) :=
      aemeasurable_iUnion_iff.2 fun n => (hcont n).aemeasurable measurableSet_Icc
    rwa [hU] at this
  have hGG' := hGm.ae_eq_mk
  have hmonoH : ∀ n, MonotoneOn H' (Icc (a n) (b n)) := by
    intro n y hy x hx hyx
    have hyxs : Icc y x ⊆ s := (Icc_subset_Icc hy.1 hx.2).trans (hsub n)
    have h0 : 0 ≤ ∫ t in y..x, w t :=
      intervalIntegral.integral_nonneg_of_ae_restrict hyx
        ((ae_restrict_of_ae_restrict_of_subset hyxs hw).mono fun t ht => ht.le)
    linarith [hinc y (hsub n hy) x (hsub n hx) hyx]
  have hqd : ∀ n, ∀ x ∈ Ioo (a n) (b n) \ T,
      HasDerivAt (fun x => Real.exp (-H x)) (-(H' x * Real.exp (-H x))) x := by
    intro n x hx
    have := (hH x ⟨Ioo_subset_Icc_self.trans (hsub n) hx.1, hx.2⟩).neg.exp
    convert this using 1
    simp only [Pi.neg_apply]
    ring
  have hΔ : ∀ n, ∀ y ∈ Icc (a n) (b n), ∀ x ∈ Icc (a n) (b n), y ≤ x →
      ENNReal.ofReal ((f x - f y) ^ 2) ≤
        (∫⁻ t in Ioo y x, hGm.mk G t) * ENNReal.ofReal (H' x - H' y) := by
    intro n y hy x hx hyx
    have hyxs : Icc y x ⊆ s := (Icc_subset_Icc hy.1 hx.2).trans (hsub n)
    have hIoo : Ioo y x ⊆ s := Ioo_subset_Icc_self.trans hyxs
    have hwiyx : IntervalIntegrable w volume y x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).2
        (hwi.integrableOn_compact_subset hyxs isCompact_Icc)
    have hcs := ofReal_sq_intervalIntegral_le_lintegral_mul (D := H' x - H' y) hyx
      (hf'm.aemeasurable.mono_measure (Measure.restrict_mono hIoo le_rfl))
      (hwm.mono_measure (Measure.restrict_mono hIoo le_rfl))
      (ae_restrict_of_ae_restrict_of_subset hIoo hw) hwiyx
      (hinc y (hsub n hy) x (hsub n hx) hyx)
    rw [hf y (hsub n hy) x (hsub n hx)] at hcs
    have e : ∫⁻ t in Ioo y x, G t = ∫⁻ t in Ioo y x, hGm.mk G t :=
      lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset hIoo hGG')
    rwa [e] at hcs
  have hbound : ∀ n, ∫⁻ x in Icc (a n) (b n), ∫⁻ y in Icc (a n) (b n),
      ENNReal.ofReal ((f x - f y) ^ 2) * (Q x * Q y) ≤ 2 * c * ∫⁻ t, G t * Q t ∂ν := by
    intro n
    refine (lintegral_lintegral_le_of_le_lintegral_Ioo_mul hT hGm.measurable_mk
      (fun x _ => Real.exp_nonneg _) (hqc.mono (hsub n)) (hqd n) (hmonoH n)
      (fun x y => by congr 1; ring) (hΔ n)).trans ?_
    have h1 : ENNReal.ofReal (∫ x in Icc (a n) (b n), Real.exp (-H x)) ≤ c :=
      ENNReal.ofReal_le_ofReal (setIntegral_mono_set hZ
        (ae_of_all _ fun x => (Real.exp_pos _).le) (ae_of_all _ (hsub n)))
    have e : ∫⁻ t in s, hGm.mk G t * Q t = ∫⁻ t in s, G t * Q t :=
      lintegral_congr_ae (hGG'.mono fun t ht => by simp only [ht])
    exact mul_le_mul' (mul_le_mul_right h1 _) ((lintegral_mono_set (hsub n)).trans_eq e)
  have hF : AEMeasurable (Function.uncurry fun x y =>
      ENNReal.ofReal ((f x - f y) ^ 2) * (Q x * Q y)) (ν.prod ν) :=
    (((hfm.comp_fst.sub hfm.comp_snd).pow_const 2).ennreal_ofReal).mul
      (hQm.comp_fst.mul hQm.comp_snd)
  have hmain := lintegral_lintegral_le_of_forall_le_of_monotone (K := fun n => Icc (a n) (b n))
    hmono hU hF hbound
  have hev := evariance_withDensity_le_lintegral_of_lintegral_lintegral_le hQm hc0
    ENNReal.ofReal_ne_top hfm hGm hmain
  have hfμ : AEStronglyMeasurable f μ :=
    (hfm.mono_ac (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable
  refine ⟨(evariance_lt_top_iff_memLp hfμ).1 (hev.trans_lt hGμ), ?_⟩
  have hμac : μ ≪ ν := withDensity_absolutelyContinuous _ _
  have hg0 : 0 ≤ᵐ[μ] fun x => f' x ^ 2 / w x :=
    (hμac.ae_le (hw.mono fun x hx => (div_nonneg (sq_nonneg _) hx.le)) :)
  rw [integral_eq_lintegral_of_nonneg_ae hg0 hg.aestronglyMeasurable]
  exact ENNReal.toReal_mono hGμ.ne hev

/-- **Poincaré form of Eq. (3.158).** If `H' x - H' y ≥ m (x - y)` for `y ≤ x` in `s` with
`m > 0` (a strongly convex `H`), then `Var f ≤ m⁻¹ ∫ f'^2` for the probability measure with
density proportional to `exp (-H)` on `s`. -/
theorem memLp_and_variance_le_integral_sq_div_of_mul_sub_le
    {s : Set ℝ} (hs : IsOpen s) (hc : Convex ℝ s) {H H' f f' : ℝ → ℝ} {T : Set ℝ} {m : ℝ}
    (hm : 0 < m) (hT : T.Countable) (hHc : ContinuousOn H s)
    (hH : ∀ x ∈ s \ T, HasDerivAt H (H' x) x)
    (hinc : ∀ y ∈ s, ∀ x ∈ s, y ≤ x → m * (x - y) ≤ H' x - H' y)
    (hf'm : AEStronglyMeasurable f' (volume.restrict s))
    (hf : ∀ y ∈ s, ∀ x ∈ s, ∫ t in y..x, f' t = f x - f y)
    (hZ : IntegrableOn (fun x => Real.exp (-H x)) s)
    (hg : Integrable (fun x => f' x ^ 2) ((volume.restrict s).tilted fun x => -H x)) :
    MemLp f 2 ((volume.restrict s).tilted fun x => -H x) ∧
      Var[f; (volume.restrict s).tilted fun x => -H x] ≤
        (∫ x, f' x ^ 2 ∂((volume.restrict s).tilted fun x => -H x)) / m := by
  have h := memLp_and_variance_le_integral_sq_div_of_tilted (w := fun _ => m) hs hc hT hHc hH
    (ae_of_all _ fun _ => hm) ((locallyIntegrable_const m).locallyIntegrableOn s)
    (fun y _ x _ hyx => by simpa [mul_comm] using hinc y ‹_› x ‹_› hyx) hf'm hf hZ
    (hg.div_const m)
  rwa [integral_div] at h

/-- **Eq. (3.158) in the book's form.** For `H` twice differentiable on the open interval `s` with
`H'' > 0`, `f` differentiable with locally integrable derivative `f'`, and `exp (-H)` integrable
on `s`, `Var f ≤ ∫ f'^2 / H''` for the probability measure with density proportional to
`exp (-H)`. -/
theorem memLp_and_variance_le_integral_sq_div_of_hasDerivAt
    {s : Set ℝ} (hs : IsOpen s) (hc : Convex ℝ s) {H H' H'' f f' : ℝ → ℝ}
    (hH : ∀ x ∈ s, HasDerivAt H (H' x) x) (hH' : ∀ x ∈ s, HasDerivAt H' (H'' x) x)
    (hpos : ∀ x ∈ s, 0 < H'' x) (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hf'i : LocallyIntegrableOn f' s) (hZ : IntegrableOn (fun x => Real.exp (-H x)) s)
    (hg : Integrable (fun x => f' x ^ 2 / H'' x) ((volume.restrict s).tilted fun x => -H x)) :
    MemLp f 2 ((volume.restrict s).tilted fun x => -H x) ∧
      Var[f; (volume.restrict s).tilted fun x => -H x] ≤
        ∫ x, f' x ^ 2 / H'' x ∂((volume.restrict s).tilted fun x => -H x) := by
  have hoc : s.OrdConnected := hc.ordConnected
  have hcontH' : ContinuousOn H' s := fun x hx => (hH' x hx).continuousAt.continuousWithinAt
  have hII : ∀ y ∈ s, ∀ x ∈ s, y ≤ x → IntervalIntegrable H'' volume y x := by
    intro y hy x hx hyx
    have hsub : Icc y x ⊆ s := hoc.out hy hx
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := H')
      ((hcontH'.mono hsub).mono (by rw [uIcc_of_le hyx])) (fun t ht => ?_) fun t ht => ?_
    · rw [min_eq_left hyx, max_eq_right hyx] at ht
      exact hH' t (hsub (Ioo_subset_Icc_self ht))
    · rw [min_eq_left hyx, max_eq_right hyx] at ht
      exact (hpos t (hsub (Ioo_subset_Icc_self ht))).le
  refine memLp_and_variance_le_integral_sq_div_of_tilted (T := ∅) (w := H'') hs hc
    countable_empty (fun x hx => (hH x hx).continuousAt.continuousWithinAt)
    (fun x hx => hH x hx.1) ((ae_restrict_iff' hs.measurableSet).2 (ae_of_all _ hpos)) ?_ ?_
    hf'i.aestronglyMeasurable ?_ hZ hg
  · rw [locallyIntegrableOn_iff hs.isLocallyClosed]
    intro k hk hkc
    rcases k.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨y, hy, hmin⟩ := hkc.exists_isMinOn hne continuousOn_id
    obtain ⟨x, hx, hmax⟩ := hkc.exists_isMaxOn hne continuousOn_id
    have hyx : y ≤ x := hmin hx
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hyx).1
      (hII y (hk hy) x (hk hx) hyx)).mono_set fun t ht => ⟨hmin ht, hmax ht⟩
  · intro y hy x hx hyx
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hH' t (hoc.uIcc_subset hy hx ht)) (hII y hy x hx hyx)).le
  · intro y hy x hx
    have hII' : IntervalIntegrable f' volume y x :=
      (hf'i.integrableOn_compact_subset (hoc.uIcc_subset hy hx) isCompact_uIcc).intervalIntegrable
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hf t (hoc.uIcc_subset hy hx ht)) hII'

end MeasureTheory
