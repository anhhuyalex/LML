/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.Probability.Moments.Variance
import TauCeti.Probability.Moments.Variance.SecondMoment
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WithDensity

/-!
# Lower semicontinuity of the extended variance

The extended variance is half the integral of the squared difference of two independent copies.
Fatou's lemma for that integral gives lower semicontinuity under convergence in distribution
(`MeasureTheory.TendstoInDistribution.evariance_le_liminf`), and hence under almost everywhere
convergence, without assuming convergence of means. A bound for all truncations of a variable is
therefore a bound for the variable (`evariance_le_of_forall_truncation_le`).
The same identity shows that a function `f` with `|f x - f y| ≤ K |h x - h y|` has variance at
most `K² Var h` (`evariance_le_mul_evariance_of_abs_sub_le`).
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-- The extended variance is at most the second moment around any point. The random variable need
not be square-integrable. For the variance of a square-integrable random variable see
`variance_le_integral_sub_const_sq`. -/
theorem evariance_le_lintegral_eNorm_sub_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (a : ℝ) :
    evariance f μ ≤ ∫⁻ x, ‖f x - a‖ₑ ^ 2 ∂μ := by
  rw [TauCeti.lintegral_eNorm_sq_eq_evariance_add]
  refine le_add_right (le_of_eq ?_)
  rw [show (fun x => f x - a) = f - fun _ => a from rfl]
  by_cases h : MemLp f 2 μ
  · rw [← h.ofReal_variance_eq, ← (h.sub (memLp_const a)).ofReal_variance_eq]
    exact congrArg _ (variance_sub_const hf a).symm
  · rw [evariance_eq_top hf h, evariance_eq_top (hf.sub aestronglyMeasurable_const) fun h' => h ?_]
    exact (h'.add (memLp_const a)).congr_norm hf (.of_forall fun x => by simp)

/-- Twice the variance of a square-integrable random variable equals the integral of the
squared difference of two independent copies. -/
theorem integral_prod_sq_sub_eq_two_mul_variance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    (∫ z : Ω × Ω, (g z.1 - g z.2) ^ 2 ∂μ.prod μ) = 2 * Var[g; μ] := by
  have h := TauCeti.integral_norm_sub_sq_prod hg
  simp only [Real.norm_eq_abs, sq_abs, probReal_univ, one_mul] at h
  rw [h, variance_eq_sub hg]
  simp only [Pi.pow_apply]

/-- **The variance with one-sided differences**: the variance is the mean of the squared positive
part of the difference of two independent copies. -/
theorem integral_integral_sq_max_sub_eq_variance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G : Ω → ℝ} (hG : MemLp G 2 μ) :
    ∫ x, ∫ y, max (G x - G y) 0 ^ 2 ∂μ ∂μ = Var[G; μ] := by
  have h1 : MemLp (fun z : Ω × Ω ↦ G z.1 - G z.2) 2 (μ.prod μ) :=
    (hG.comp_measurePreserving measurePreserving_fst).sub
      (hG.comp_measurePreserving measurePreserving_snd)
  have h2 : Integrable (fun z : Ω × Ω ↦ max (G z.1 - G z.2) 0 ^ 2) (μ.prod μ) := by
    have h := (h1.sup (MemLp.zero (ε := ℝ))).integrable_sq
    exact h
  have h3 := integral_prod_swap (μ := μ) (ν := μ) fun z : Ω × Ω ↦ max (G z.1 - G z.2) 0 ^ 2
  have h4 := integral_prod_sq_sub_eq_two_mul_variance hG
  have h5 := integral_add h2 h2.swap
  have h6 (z : Ω × Ω) : (G z.1 - G z.2) ^ 2 = max (G z.1 - G z.2) 0 ^ 2 +
      max (G z.2 - G z.1) 0 ^ 2 := by
    rcases le_total (G z.1) (G z.2) with h | h
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
      ring
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]
      ring
  simp only [h6] at h4
  rw [← integral_prod _ h2]
  simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] at h5 h3
  linarith

/-- Twice the extended variance equals the integral of the squared difference of independent
copies. This includes the case of a random variable with infinite second moment. -/
theorem lintegral_prod_sq_sub_eq_two_mul_evariance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : AEMeasurable g μ) :
    (∫⁻ z : Ω × Ω, ENNReal.ofReal ((g z.1 - g z.2) ^ 2) ∂μ.prod μ) = 2 * evariance g μ := by
  have hm : AEMeasurable (fun z : Ω × Ω => (g z.1 - g z.2) ^ 2) (μ.prod μ) :=
    (hg.comp_fst.sub hg.comp_snd).pow_const 2
  by_cases h : MemLp g 2 μ
  · have hd : MemLp (fun z : Ω × Ω => g z.1 - g z.2) 2 (μ.prod μ) :=
      (h.comp_fst μ).sub (h.comp_snd μ)
    rw [← ofReal_integral_eq_lintegral_ofReal hd.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
      integral_prod_sq_sub_eq_two_mul_variance h,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), h.ofReal_variance_eq]
    norm_num
  · rw [evariance_eq_top hg.aestronglyMeasurable h, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
    by_contra! hfin
    have hi := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _)).mp hfin
    obtain ⟨y, hy⟩ := hi.prod_left_ae.exists
    have hj := integrable_norm_sub_pow_of_integrable_norm_sub_pow hg.aestronglyMeasurable
      (m := 2) (c := g y) (by simpa only [Real.norm_eq_abs, sq_abs] using hy) 0
    exact h ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr (by
      simpa only [sub_zero, Real.norm_eq_abs, sq_abs] using hj))

/-- **A Lipschitz function of a random variable has a smaller variance:** if
`|f x - f y| ≤ K |h x - h y|` for all `x, y`, then `Var f ≤ K² Var h`. The variances may be
infinite. -/
theorem evariance_le_mul_evariance_of_abs_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f h : Ω → ℝ}
    (hf : AEMeasurable f μ) (hh : AEMeasurable h μ) {K : ℝ≥0}
    (hK : ∀ x y, |f x - f y| ≤ K * |h x - h y|) :
    evariance f μ ≤ (K : ℝ≥0∞) ^ 2 * evariance h μ := by
  have h2 : (2 : ℝ≥0∞) * evariance f μ ≤ 2 * ((K : ℝ≥0∞) ^ 2 * evariance h μ) := by
    rw [← lintegral_prod_sq_sub_eq_two_mul_evariance hf, mul_left_comm,
      ← lintegral_prod_sq_sub_eq_two_mul_evariance hh, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun z => ?_
    calc ENNReal.ofReal ((f z.1 - f z.2) ^ 2)
        ≤ ENNReal.ofReal ((K : ℝ) ^ 2 * (h z.1 - h z.2) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← sq_abs, ← sq_abs (h z.1 - h z.2), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hK z.1 z.2) 2
      _ = (K : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((h z.1 - h z.2) ^ 2) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow K.coe_nonneg,
            ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2

/-- The extended variance of a random variable is that of its law. -/
lemma evariance_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
    {Y : Ω → Ω'} {f : Ω' → ℝ} (hf : AEMeasurable f (μ.map Y)) (hY : AEMeasurable Y μ) :
    evariance f (μ.map Y) = evariance (fun ω => f (Y ω)) μ := by
  simp only [evariance]
  rw [lintegral_map' (by fun_prop) hY, integral_map hY hf.aestronglyMeasurable]

private lemma lintegral_prod_map_sq_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ) :
    ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂((μ.map Y).prod (μ.map Y)) = 2 * evariance Y μ := by
  have := (Measure.isProbabilityMeasure_map_iff hY).2 ‹_›
  exact (lintegral_prod_sq_sub_eq_two_mul_evariance aemeasurable_id).trans
    (congrArg _ (evariance_map aemeasurable_id hY))

/-- **The extended variance is lower semicontinuous under convergence in distribution.** The random
variables may live on different probability spaces, their variances may be infinite, and their
means need not converge. -/
theorem _root_.MeasureTheory.TendstoInDistribution.evariance_le_liminf {ι Ω' : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω'] {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {l : Filter ι}
    {X : ∀ i, Ω i → ℝ} {Z : Ω' → ℝ} (h : TendstoInDistribution X l Z μ μ') :
    evariance Z μ' ≤ liminf (fun i => evariance (X i) (μ i)) l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hf : LowerSemicontinuous fun z : ℝ × ℝ => ENNReal.ofReal ((z.1 - z.2) ^ 2) :=
    (ENNReal.continuous_ofReal.comp (by fun_prop)).lowerSemicontinuous
  have h1 := TauCeti.le_liminf_lintegral_of_tendsto_probabilityMeasure hf
    ((ProbabilityMeasure.continuous_prod.tendsto _).comp (h.tendsto.prodMk_nhds h.tendsto))
  simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_prod,
    Measure.coe_toProbabilityMeasure,
    lintegral_prod_map_sq_sub h.aemeasurable_limit,
    fun i => lintegral_prod_map_sq_sub (h.forall_aemeasurable i)] at h1
  rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofNat_ne_top] at h1
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h1

/-- Extended variance is lower semicontinuous under almost everywhere convergence. -/
theorem evariance_le_liminf_of_ae_tendsto
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {X : Ω → ℝ} {Y : ι → Ω → ℝ}
    (hm : ∀ i, AEMeasurable (Y i) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => Y i x) l (𝓝 (X x))) :
    evariance X μ ≤ liminf (fun i => evariance (Y i) μ) l :=
  (tendstoInDistribution_of_ae_tendsto hm (aemeasurable_of_tendsto_metrizable_ae l hm hlim)
    hlim).evariance_le_liminf

/-- **Reduction to bounded variables.** A bound on the variances of all truncations of `X` is a
bound on the variance of `X`. -/
theorem evariance_le_of_forall_truncation_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEMeasurable X μ) {B : ℝ≥0∞}
    (h : ∀ k : ℕ, evariance (fun ω => max (-k) (min k (X ω))) μ ≤ B) : evariance X μ ≤ B :=
  (evariance_le_liminf_of_ae_tendsto (Y := fun (k : ℕ) ω => max (-k) (min k (X ω)))
    (fun k => by fun_prop) (ae_of_all _ fun ω => tendsto_max_neg_min_natCast (X ω))).trans
    (liminf_le_of_frequently_le' (.of_forall h))

/-- **A variance bound passes to an almost everywhere limit.** If `X i → Y` almost everywhere along
a countably generated filter and eventually `X i ∈ L²` with `Var (X i) ≤ V`, then `Y ∈ L²` and
`Var Y ≤ V`. -/
theorem memLp_two_and_variance_le_of_ae_tendsto {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {X : ι → Ω → ℝ}
    {Y : Ω → ℝ} {V : ℝ} (hX : ∀ᶠ i in l, MemLp (X i) 2 μ ∧ Var[X i; μ] ≤ V)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun i => X i ω) l (𝓝 (Y ω))) : MemLp Y 2 μ ∧ Var[Y; μ] ≤ V := by
  obtain ⟨x, hx, hx'⟩ := exists_seq_forall_of_frequently hX.frequently
  have hV : 0 ≤ V := (variance_nonneg _ _).trans (hx' 0).2
  have hlim' : ∀ᵐ ω ∂μ, Tendsto (fun n => X (x n) ω) atTop (𝓝 (Y ω)) :=
    hlim.mono fun ω hω => hω.comp hx
  have hev : evariance Y μ ≤ ENNReal.ofReal V := by
    refine (evariance_le_liminf_of_ae_tendsto (fun n => (hx' n).1.aemeasurable) hlim').trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_))
    rw [← (hx' n).1.ofReal_variance_eq]
    exact ENNReal.ofReal_le_ofReal (hx' n).2
  exact ⟨(evariance_lt_top_iff_memLp (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hx' n).1.aestronglyMeasurable) hlim')).1 (hev.trans_lt ENNReal.ofReal_lt_top),
    ENNReal.toReal_le_of_le_ofReal hV hev⟩

/-- **Variance bounds pass to an almost everywhere limit, with the limit of the bounds.** If
`X i → Y` almost everywhere along a countably generated filter, eventually `X i ∈ L²` with
`Var (X i) ≤ b i`, and `b i → c`, then `Y ∈ L²` and `Var Y ≤ c`. -/
theorem memLp_two_and_variance_le_of_ae_tendsto_of_tendsto {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {X : ι → Ω → ℝ} {Y : Ω → ℝ} {b : ι → ℝ} {c : ℝ}
    (hX : ∀ᶠ i in l, MemLp (X i) 2 μ ∧ Var[X i; μ] ≤ b i)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun i => X i ω) l (𝓝 (Y ω))) (hb : Tendsto b l (𝓝 c)) :
    MemLp Y 2 μ ∧ Var[Y; μ] ≤ c := by
  have h (ε : ℝ) (hε : 0 < ε) : MemLp Y 2 μ ∧ Var[Y; μ] ≤ c + ε :=
    memLp_two_and_variance_le_of_ae_tendsto ((hX.and (hb.eventually_le_const
      (lt_add_of_pos_right c hε))).mono fun _ hi => ⟨hi.1.1, hi.1.2.trans hi.2⟩) hlim
  exact ⟨(h 1 one_pos).1, le_of_forall_pos_le_add fun ε hε => (h ε hε).2⟩

/-- A double-integral bound gives a bound on the extended variance of a density. Let
`μ = ν.withDensity (c⁻¹ Q)` be a probability measure. If
`∫∫ (f x - f y)² Q x Q y dν dν ≤ 2 c ∫ G Q dν`, then `eVar[f; μ] ≤ ∫ G dμ`. -/
theorem evariance_withDensity_le_lintegral_of_lintegral_lintegral_le
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν] {Q : Ω → ℝ≥0∞} {c : ℝ≥0∞}
    (hQ : AEMeasurable Q ν)
    (hc0 : c ≠ 0) (hc : c ≠ ⊤) {f : Ω → ℝ} {G : Ω → ℝ≥0∞}
    [IsProbabilityMeasure (ν.withDensity fun x => c⁻¹ * Q x)]
    (hf : AEMeasurable f ν) (hG : AEMeasurable G ν)
    (h : ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2) * (Q x * Q y) ∂ν ∂ν ≤
      2 * c * ∫⁻ t, G t * Q t ∂ν) :
    evariance f (ν.withDensity fun x => c⁻¹ * Q x) ≤
      ∫⁻ t, G t ∂ν.withDensity fun x => c⁻¹ * Q x := by
  have hρ : AEMeasurable (fun x => c⁻¹ * Q x) ν := hQ.const_mul _
  have hρρ : AEMeasurable (fun z : Ω × Ω => c⁻¹ * Q z.1 * (c⁻¹ * Q z.2)) (ν.prod ν) :=
    hρ.comp_fst.mul hρ.comp_snd
  have hD : AEMeasurable (fun z : Ω × Ω => ENNReal.ofReal ((f z.1 - f z.2) ^ 2)) (ν.prod ν) :=
    ((hf.comp_fst.sub hf.comp_snd).pow_const 2).ennreal_ofReal
  have hJ : AEMeasurable (fun z : Ω × Ω => ENNReal.ofReal ((f z.1 - f z.2) ^ 2) *
      (Q z.1 * Q z.2)) (ν.prod ν) := hD.mul (hQ.comp_fst.mul hQ.comp_snd)
  have h2 : 2 * eVar[f; ν.withDensity fun x => c⁻¹ * Q x] = c⁻¹ * c⁻¹ *
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2) * (Q x * Q y) ∂ν ∂ν := by
    rw [← lintegral_prod_sq_sub_eq_two_mul_evariance
      (hf.mono_ac (withDensity_absolutelyContinuous _ _)), prod_withDensity₀ hρ hρ]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hρρ hD,
      ← lintegral_prod _ hJ, ← lintegral_const_mul'' _ hJ]
    exact lintegral_congr fun z => by simp only [Pi.mul_apply]; ring
  have h3 : 2 * eVar[f; ν.withDensity fun x => c⁻¹ * Q x] ≤
      2 * ∫⁻ t, G t ∂ν.withDensity fun x => c⁻¹ * Q x := by
    rw [h2, lintegral_withDensity_const_mul hQ hG]
    calc c⁻¹ * c⁻¹ * ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2) * (Q x * Q y) ∂ν ∂ν
        ≤ c⁻¹ * c⁻¹ * (2 * c * ∫⁻ t, G t * Q t ∂ν) := by gcongr
      _ = 2 * (c⁻¹ * ∫⁻ t, G t * Q t ∂ν) * (c⁻¹ * c) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hc0 hc, mul_one]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h3

end ProbabilityTheory
