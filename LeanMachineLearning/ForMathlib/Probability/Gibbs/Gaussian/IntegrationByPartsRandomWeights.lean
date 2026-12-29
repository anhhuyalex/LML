/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.IntegrationByPartsCountable
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AverageLipschitz
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExp
import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.PiProd

/-!
# Gaussian integration by parts with random weights

Let `α` be a countable configuration space, `(x, y)` a centred Gaussian field on `α`, and
`W z a ≥ 0` random summable weights that are independent of the field. The Gibbs measure has the
weights `W z a * exp (y a)`. Gaussian integration by parts holds in expectation over the weights and
the field. No integrability has to be assumed, because the expected Gibbs average of `|x a|` has a
bound that does not depend on the weights (`lintegral_gibbs_mul_abs_le`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- A Gibbs series of measurable weights and measurable observables is a measurable function of
the parameter. -/
theorem measurable_tsum_prod_div_mul {X α K : Type*} [MeasurableSpace X] [Fintype K]
    [Countable α]
    (W : X → α → ℝ) (hW : ∀ a, Measurable fun x => W x a) (Ψ : (K → α) → X → ℝ)
    (hΨ : ∀ τ, Measurable (Ψ τ)) :
    Measurable fun x => ∑' τ : K → α, (∏ k, W x (τ k) / ∑' c, W x c) * Ψ τ x := by
  have hZ : Measurable fun x => ∑' c, W x c := Measurable.tsum hW
  exact Measurable.tsum fun τ => (Finset.measurable_prod _ fun k _ => (hW (τ k)).div hZ).mul
    (hΨ τ)

/-- **A Cauchy--Schwarz inequality for exponential weights:**
`(∑ G)² ≤ (∑ G e^y) (∑ G e^{-y})`. -/
theorem sq_tsum_le_tsum_mul_exp_mul_tsum {α : Type*} {G y : α → ℝ} (hG : ∀ a, 0 ≤ G a)
    (hs : Summable G) (h1 : Summable fun a => G a * Real.exp (y a))
    (h2 : Summable fun a => G a * Real.exp (-y a)) :
    (∑' a, G a) ^ 2 ≤ (∑' a, G a * Real.exp (y a)) * ∑' a, G a * Real.exp (-y a) := by
  set T := ∑' a, G a
  set Z := ∑' a, G a * Real.exp (y a)
  set N := ∑' a, G a * Real.exp (-y a)
  have hZ : 0 ≤ Z := tsum_nonneg fun a => mul_nonneg (hG a) (Real.exp_pos _).le
  have key : ∀ c : ℝ, 2 * c * T ≤ c ^ 2 * Z + N := fun c => by
    have h := hs.mul_left (2 * c)
    have h' := (h1.mul_left (c ^ 2)).add h2
    have := h.tsum_le_tsum (fun a => ?_) h'
    · rwa [tsum_mul_left, (h1.mul_left (c ^ 2)).tsum_add h2, tsum_mul_left] at this
    · have e : Real.exp (y a) * Real.exp (-y a) = 1 := by rw [← Real.exp_add]; simp
      have : 2 * c ≤ c ^ 2 * Real.exp (y a) + Real.exp (-y a) := by
        have hh : 0 ≤ (c * Real.exp (y a) - 1) ^ 2 * Real.exp (-y a) := by positivity
        have : (c * Real.exp (y a) - 1) ^ 2 * Real.exp (-y a) =
          c ^ 2 * Real.exp (y a) * (Real.exp (y a) * Real.exp (-y a))
            - 2 * c * (Real.exp (y a) * Real.exp (-y a)) + Real.exp (-y a) := by ring
        rw [this, e] at hh
        linarith
      nlinarith [mul_le_mul_of_nonneg_left this (hG a)]
  rcases hZ.eq_or_lt with h0 | hpos
  · have hz : T = 0 := by
      have h := (hasSum_zero_iff_of_nonneg
        (fun a => mul_nonneg (hG a) (Real.exp_pos (y a)).le)).1
        (by have := h1.hasSum; rwa [show ∑' a, G a * Real.exp (y a) = 0 from h0.symm] at this)
      have : G = 0 := funext fun a => by
        have := congrFun h a
        simpa [(Real.exp_pos (y a)).ne'] using this
      simp [T, this]
    rw [hz, ← h0]; simp
  · have h := key (T / Z)
    have e1 : 2 * (T / Z) * T = 2 * (T ^ 2 / Z) := by ring
    have e2 : (T / Z) ^ 2 * Z = T ^ 2 / Z := by field_simp
    rw [e1, e2] at h
    have : T ^ 2 / Z ≤ N := by linarith
    rwa [div_le_iff₀ hpos, mul_comm] at this

/-- **Normalization by the total mass.** For weights `G ≥ 0` with sum `T`, the average of `c ≥ 0`
for the weights `G e^y` is at most `(∑ (G / T) c e^y) (∑ (G / T) e^{-y})`. The denominator
`∑ G e^y` is replaced with the help of `sq_tsum_le_tsum_mul_exp_mul_tsum`. -/
theorem tsum_mul_exp_div_tsum_mul_le {α : Type*} {G y c : α → ℝ} (hG : ∀ a, 0 ≤ G a)
    (hc : ∀ a, 0 ≤ c a) (hs : Summable G) (h1 : Summable fun a => G a * Real.exp (y a))
    (h2 : Summable fun a => G a * Real.exp (-y a)) :
    ∑' a, G a * Real.exp (y a) / (∑' b, G b * Real.exp (y b)) * c a ≤
      (∑' a, G a / (∑' b, G b) * (c a * Real.exp (y a))) *
        ∑' a, G a / (∑' b, G b) * Real.exp (-y a) := by
  have hJ := sq_tsum_le_tsum_mul_exp_mul_tsum hG hs h1 h2
  have hT : 0 ≤ ∑' b, G b := tsum_nonneg hG
  have hZ : 0 ≤ ∑' b, G b * Real.exp (y b) :=
    tsum_nonneg fun a => mul_nonneg (hG a) (Real.exp_pos _).le
  have hA : 0 ≤ ∑' a, G a * (c a * Real.exp (y a)) :=
    tsum_nonneg fun a => mul_nonneg (hG a) (mul_nonneg (hc a) (Real.exp_pos _).le)
  have e : ∀ a, G a * Real.exp (y a) / (∑' b, G b * Real.exp (y b)) * c a =
      G a * (c a * Real.exp (y a)) / ∑' b, G b * Real.exp (y b) := fun a => by ring
  simp_rw [e, div_mul_eq_mul_div, tsum_div_const]
  rcases hT.eq_or_lt with h0 | hTpos
  · have : G = 0 := (hasSum_zero_iff_of_nonneg hG).1 (by rw [h0]; exact hs.hasSum)
    simp [this]
  have hZpos : 0 < ∑' b, G b * Real.exp (y b) := hZ.lt_of_ne fun h => by
    rw [← h, zero_mul] at hJ
    exact (pow_pos hTpos 2).not_ge hJ
  rw [div_mul_div_comm, ← sq, div_le_div_iff₀ hZpos (pow_pos hTpos 2)]
  linarith [mul_le_mul_of_nonneg_left hJ hA]

/-- **A Gibbs average as an average over two replicas of the reference measure.** For weights
`G ≥ 0` with sum `T` and `c ≥ 0`, the average of `c` for the weights `G e^y` is at most
`∑ₐ ∑ᵦ (G a / T) (G b / T) c(a) e^{y(a) - y(b)}`, as a series in `[0, ∞]`. -/
theorem ofReal_tsum_mul_exp_div_tsum_mul_le {α : Type*} {G y c : α → ℝ} (hG : ∀ a, 0 ≤ G a)
    (hc : ∀ a, 0 ≤ c a) (hs : Summable G) (h1 : Summable fun a => G a * Real.exp (y a))
    (h2 : Summable fun a => G a * Real.exp (-y a))
    (h3 : Summable fun a => G a * (c a * Real.exp (y a))) :
    ENNReal.ofReal (∑' a, G a * Real.exp (y a) / (∑' b, G b * Real.exp (y b)) * c a) ≤
      ∑' a, ENNReal.ofReal (G a / ∑' b, G b) * ∑' b, ENNReal.ofReal (G b / ∑' b, G b) *
        ENNReal.ofReal (c a * Real.exp (y a - y b)) := by
  have hp : ∀ a, 0 ≤ G a / ∑' b, G b := fun a => div_nonneg (hG a) (tsum_nonneg hG)
  have hce : ∀ a, 0 ≤ c a * Real.exp (y a) := fun a => mul_nonneg (hc a) (Real.exp_pos _).le
  have s1 : Summable fun a => G a / (∑' b, G b) * (c a * Real.exp (y a)) := by
    simpa only [div_mul_eq_mul_div] using h3.div_const _
  have s2 : Summable fun a => G a / (∑' b, G b) * Real.exp (-y a) := by
    simpa only [div_mul_eq_mul_div] using h2.div_const _
  refine (ENNReal.ofReal_le_ofReal (tsum_mul_exp_div_tsum_mul_le hG hc hs h1 h2)).trans_eq ?_
  rw [ENNReal.ofReal_mul (tsum_nonneg fun a => mul_nonneg (hp a) (hce a)),
    ENNReal.ofReal_tsum_of_nonneg (fun a => mul_nonneg (hp a) (hce a)) s1,
    ENNReal.ofReal_tsum_of_nonneg (fun a => mul_nonneg (hp a) (Real.exp_pos _).le) s2,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  rw [ENNReal.ofReal_mul (hp a), mul_assoc, ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun b => ?_
  have hexp : c a * Real.exp (y a - y b) = c a * Real.exp (y a) * Real.exp (-y b) := by
    rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
  rw [hexp, ENNReal.ofReal_mul (hp b), ENNReal.ofReal_mul (hce a), mul_left_comm]

/-- The integral of a countable combination `∑ᵢ qᵢ hᵢ` of functions with `∫ hᵢ ≤ K` is at most
`(∑ᵢ qᵢ) K`. -/
theorem _root_.MeasureTheory.lintegral_tsum_const_mul_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Countable ι] (q : ι → ℝ≥0∞) {h : ι → Ω → ℝ≥0∞}
    (hm : ∀ i, AEMeasurable (h i) μ) {K : ℝ≥0∞} (hK : ∀ i, ∫⁻ ω, h i ω ∂μ ≤ K) :
    ∫⁻ ω, ∑' i, q i * h i ω ∂μ ≤ (∑' i, q i) * K := by
  rw [lintegral_tsum fun i => (hm i).const_mul _, ← ENNReal.tsum_mul_right]
  refine _root_.tsum_le_tsum fun i => ?_
  rw [lintegral_const_mul'' _ (hm i)]
  gcongr
  exact hK i

/-- **A bound that does not depend on the weights.** For Gaussian variables `y a` that are centred
with variance at most `v`, and variables `x a` with second moment at most `v`, the expected Gibbs
average of `|x a|` for the weights `G a * exp (y a)` is at most `√v * exp (4 v)`. -/
theorem lintegral_gibbs_mul_abs_le {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Countable α] {x y : α → Ω → ℝ} (hy : IsGaussianProcess y μ)
    (hy0 : ∀ a, ∫ ω, y a ω ∂μ = 0) {v : ℝ} (hx : ∀ a, MemLp (x a) 2 μ)
    (hxv : ∀ a, ∫ ω, x a ω ^ 2 ∂μ ≤ v) (hyv : ∀ a, ∫ ω, y a ω ^ 2 ∂μ ≤ v) {G : α → ℝ}
    (hG : ∀ a, 0 ≤ G a) (hGs : Summable G) :
    ∫⁻ ω, ENNReal.ofReal (∑' a, G a * Real.exp (y a ω) / (∑' b, G b * Real.exp (y b ω)) *
      |x a ω|) ∂μ ≤ ENNReal.ofReal (√v * Real.exp (4 * v)) := by
  have hP := hy.isProbabilityMeasure
  have hym : ∀ b, MemLp (y b) 2 μ := fun b => (hy.hasGaussianLaw_eval b).memLp_two
  have hZv : ∀ a b, ∫ ω, (y a ω - y b ω) ^ 2 ∂μ ≤ 4 * v := fun a b => by
    have h := integral_sq_sub_le_two_mul_add (Y := fun _ => 0)
      (by simpa using (hym a).integrable_sq) (by simpa using (hym b).integrable_sq)
    simp only [sub_zero, zero_sub, neg_sq] at h
    linarith [hyv a, hyv b]
  have hm : ∀ a b, AEStronglyMeasurable (fun ω => |x a ω| * Real.exp (y a ω - y b ω)) μ :=
    fun a b => (hx a).abs.aestronglyMeasurable.mul
      (Real.continuous_exp.comp_aestronglyMeasurable ((hym a).sub (hym b)).aestronglyMeasurable)
  have hterm : ∀ a b, ∫⁻ ω, ENNReal.ofReal (|x a ω| * Real.exp (y a ω - y b ω)) ∂μ ≤
      ENNReal.ofReal (√v * Real.exp (4 * v)) := fun a b => by
    have h := eLpNorm_one_mul_exp_le (X := fun ω => |x a ω|) (Z := fun ω => y a ω - y b ω)
      hy.hasGaussianLaw_fun_sub
      (by rw [integral_sub ((hym a).integrable one_le_two) ((hym b).integrable one_le_two),
        hy0, hy0, sub_zero]) (hx a).abs (a := v) (v := 4 * v) (by simpa using hxv a) (hZv a b)
    rw [eLpNorm_one_eq_lintegral_eNorm (hm a b)] at h
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h
    rw [Real.eNorm_eq_ofReal (by positivity)]
  have hsum : ∑' a, ENNReal.ofReal (G a / ∑' b, G b) ≤ 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun a => G a / ∑' b, G b)
      (fun a => div_nonneg (hG a) (tsum_nonneg hG)) (hGs.div_const _), tsum_div_const]
    exact ENNReal.ofReal_le_one.2 (div_self_le_one _)
  have hone : ∀ {q C : ℝ≥0∞}, q ≤ 1 → q * C ≤ C := fun h => mul_le_of_le_one_left' h
  refine (lintegral_mono_ae ?_).trans <| (lintegral_tsum_const_mul_le _
    (fun a => AEMeasurable.tsum fun b => (hm a b).aemeasurable.ennreal_ofReal.const_mul _)
    fun a => (lintegral_tsum_const_mul_le _ (fun b => (hm a b).aemeasurable.ennreal_ofReal)
      (hterm a)).trans (hone hsum)).trans (hone hsum)
  filter_upwards [(ae_summable_and_integrable_tsum_exp hG hGs hy.hasGaussianLaw_eval hyv).1,
    (ae_summable_and_integrable_tsum_exp (Z := fun a ω => - y a ω) hG hGs
      (fun a => (hy.hasGaussianLaw_eval a).fun_neg) (v := v) (by simpa using hyv)).1,
    (ae_summable_and_integrable_tsum_mul_exp hG hGs hy.hasGaussianLaw_eval hx hxv hyv).1]
    with ω h1 h2 h3
  exact ofReal_tsum_mul_exp_div_tsum_mul_le hG (fun _ => abs_nonneg _) hGs h1 h2 h3

section Product

variable {E Ω α R : Type*} [MeasurableSpace E] [MeasurableSpace Ω] [Countable α] [Fintype R]
  {ρ : Measure E} [IsFiniteMeasure ρ] {μ : Measure Ω} {x y : α → Ω → ℝ} {v : ℝ}
  {W : E → α → ℝ}

/-- **Integrability of the Gibbs average of a field with random weights.** The weights
`W z a * exp (y a)` contain random variables `W z a` that are independent of the fields `x` and
`y`. -/
theorem integrable_prod_gibbs_mul_eval (hy : IsGaussianProcess y μ)
    (hxm : ∀ a, Measurable (x a)) (hym : ∀ a, Measurable (y a))
    (hx2 : ∀ a, MemLp (x a) 2 μ) (hy0 : ∀ a, ∫ ω, y a ω ∂μ = 0)
    (hxv : ∀ a, ∫ ω, x a ω ^ 2 ∂μ ≤ v) (hyv : ∀ a, ∫ ω, y a ω ^ 2 ∂μ ≤ v)
    (hWm : ∀ a, Measurable fun z => W z a)
    (hW : ∀ᵐ z ∂ρ, (∀ a, 0 ≤ W z a) ∧ Summable (W z))
    (r₀ : R) {Φ : (R → α) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hΦ : ∀ σ, |Φ σ| ≤ M) :
    Integrable (fun p : E × Ω => ∑' σ : R → α, (∏ r, W p.1 (σ r) * Real.exp (y (σ r) p.2) /
        ∑' b, W p.1 b * Real.exp (y b p.2)) * (Φ σ * x (σ r₀) p.2)) (ρ.prod μ) := by
  have hP := hy.isProbabilityMeasure
  have hLm := measurable_tsum_prod_div_mul (K := R) (fun (p : E × Ω) a =>
    W p.1 a * Real.exp (y a p.2)) (fun a =>
    ((hWm a).comp measurable_fst).mul (Real.measurable_exp.comp ((hym a).comp measurable_snd)))
    (fun σ p => Φ σ * x (σ r₀) p.2)
    fun σ => measurable_const.mul ((hxm _).comp measurable_snd)
  refine ⟨hLm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hLm.eNorm.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal M *
    ENNReal.ofReal (√v * Real.exp (4 * v))) ?_) (by
      rw [lintegral_const]; exact ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _))
  filter_upwards [hW] with z ⟨hz0, hzs⟩
  refine le_trans ?_ (mul_le_mul_right (lintegral_gibbs_mul_abs_le hy hy0 hx2 hxv hyv hz0 hzs) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [(ae_summable_and_integrable_tsum_mul_exp hz0 hzs hy.hasGaussianLaw_eval hx2
    hxv hyv).1] with ω hω
  rw [← ENNReal.ofReal_mul hM, Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw0 : ∀ a, 0 ≤ W z a * Real.exp (y a ω) := fun a => mul_nonneg (hz0 a) (Real.exp_pos _).le
  by_cases h0 : ∑' b, W z b * Real.exp (y b ω) = 0
  · have : ∀ σ : R → α, (∏ r, W z (σ r) * Real.exp (y (σ r) ω) /
        ∑' b, W z b * Real.exp (y b ω)) * (Φ σ * x (σ r₀) ω) = 0 := fun σ => by
      rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (by rw [h0, div_zero]), zero_mul]
    simp_rw [this, tsum_zero, abs_zero]
    exact mul_nonneg hM (tsum_nonneg fun a => mul_nonneg (div_nonneg (hw0 a) (tsum_nonneg hw0))
      (abs_nonneg _))
  · exact abs_tsum_prod_pi_mul_eval_le (w := fun a => W z a * Real.exp (y a ω) /
      ∑' b, W z b * Real.exp (y b ω)) (fun a => div_nonneg (hw0 a) (tsum_nonneg hw0))
      ((by_contra fun h => h0 (tsum_eq_zero_of_not_summable h) :
        Summable fun a => W z a * Real.exp (y a ω)).div_const _)
      (tsum_div_tsum_eq_one_of_ne_zero h0)
      ((hω.div_const (∑' b, W z b * Real.exp (y b ω))).congr fun a => by ring) hΦ r₀

/-- Integrability of the Gibbs average of a bounded observable for the weights
`W z a * exp (y a)`. -/
theorem integrable_prod_gibbs_of_bound (hym : ∀ a, Measurable (y a))
    [IsFiniteMeasure μ] (hWm : ∀ a, Measurable fun z => W z a)
    (hW : ∀ᵐ z ∂ρ, ∀ a, 0 ≤ W z a)
    {Ψ : (R → α) → ℝ} {K : ℝ} (hK : 0 ≤ K) (hΨ : ∀ σ, |Ψ σ| ≤ K) :
    Integrable (fun p : E × Ω => ∑' σ : R → α, (∏ r, W p.1 (σ r) * Real.exp (y (σ r) p.2) /
        ∑' b, W p.1 b * Real.exp (y b p.2)) * Ψ σ) (ρ.prod μ) := by
  have hLm := measurable_tsum_prod_div_mul (K := R) (fun (p : E × Ω) a =>
    W p.1 a * Real.exp (y a p.2)) (fun a =>
    ((hWm a).comp measurable_fst).mul (Real.measurable_exp.comp ((hym a).comp measurable_snd)))
    (fun σ _ => Ψ σ) fun σ => measurable_const
  have hae : ∀ᵐ p : E × Ω ∂ρ.prod μ, ∀ a, 0 ≤ W p.1 a :=
    Measure.quasiMeasurePreserving_fst.ae hW
  refine Integrable.of_bound hLm.aestronglyMeasurable K (hae.mono fun p hz0 => ?_)
  have h := abs_tsum_prod_div_mul_le_of_nonneg (W := fun a => W p.1 a * Real.exp (y a p.2))
    (fun a => mul_nonneg (hz0 a) (Real.exp_pos _).le) hK hΨ
  rw [Real.norm_eq_abs]
  exact h

/-- **Gaussian integration by parts with random weights.** For the Gibbs weights
`W z a * exp (y a)`, where the random variables `W z a` are nonnegative, summable and independent of
the centred Gaussian fields `x` and `y` with `C a b = E x(a) y(b)`,
`E⟨Φ x(σ^{r₀})⟩ = E⟨Φ (∑_r C(σ^{r₀}, σ^r) - n C(σ^{r₀}, σ^{n+1}))⟩`.
The proof applies the formula for deterministic weights for every `z` and integrates over `z`. -/
theorem integral_prod_gibbs_ibp (hxy : IsGaussianProcess (Sum.elim x y) μ)
    (hxm : ∀ a, Measurable (x a)) (hym : ∀ a, Measurable (y a))
    (hx0 : ∀ a, ∫ ω, x a ω ∂μ = 0) (hy0 : ∀ a, ∫ ω, y a ω ∂μ = 0)
    (hxv : ∀ a, ∫ ω, x a ω ^ 2 ∂μ ≤ v) (hyv : ∀ a, ∫ ω, y a ω ^ 2 ∂μ ≤ v)
    (C : α → α → ℝ) (hC : ∀ a b, C a b = ∫ ω, x a ω * y b ω ∂μ)
    (hWm : ∀ a, Measurable fun z => W z a)
    (hW : ∀ᵐ z ∂ρ, (∀ a, 0 ≤ W z a) ∧ Summable (W z))
    (r₀ : R) {Φ : (R → α) → ℝ} {M : ℝ} (hΦ : ∀ σ, |Φ σ| ≤ M) :
    ∫ p : E × Ω, ∑' σ : R → α, (∏ r, W p.1 (σ r) * Real.exp (y (σ r) p.2) /
        ∑' b, W p.1 b * Real.exp (y b p.2)) * (Φ σ * x (σ r₀) p.2) ∂(ρ.prod μ) =
      ∫ p : E × Ω, ∑' τ : Option R → α, (∏ o, W p.1 (τ o) * Real.exp (y (τ o) p.2) /
        ∑' b, W p.1 b * Real.exp (y b p.2)) * (Φ (fun r => τ (some r)) *
          (∑ r, C (τ (some r₀)) (τ (some r)) -
            Fintype.card R * C (τ (some r₀)) (τ none))) ∂(ρ.prod μ) := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
  · have : IsEmpty (R → α) := ⟨fun σ => hα.elim (σ r₀)⟩
    have : IsEmpty (Option R → α) := ⟨fun σ => hα.elim (σ none)⟩
    simp only [tsum_empty]
  have hP := hxy.isProbabilityMeasure
  have hM : 0 ≤ M := (abs_nonneg _).trans (hΦ fun _ => a₀)
  have hy : IsGaussianProcess y μ := hxy.comp_right Sum.inr
  have hx2 : ∀ b, MemLp (x b) 2 μ := fun b =>
    (hxy.hasGaussianLaw_eval (t := Sum.inl b)).memLp_two
  have hCb : ∀ a b, |C a b| ≤ v := fun a b => by
    have h := abs_integral_mul_le_weighted_add (hx2 a) (hy.hasGaussianLaw_eval b).memLp_two one_pos
    rw [hC]
    linarith [hxv a, hyv b]
  have hv : 0 ≤ v := (abs_nonneg _).trans (hCb a₀ a₀)
  rw [integral_prod _ (integrable_prod_gibbs_mul_eval hy hxm hym hx2 hy0 hxv hyv hWm hW r₀ hM hΦ),
    integral_prod _ (integrable_prod_gibbs_of_bound (R := Option R) hym hWm (hW.mono fun _ h => h.1)
      (K := M * (Fintype.card R * v + Fintype.card R * v)) (by positivity)
      (abs_mul_sum_sub_card_mul_le hCb hΦ r₀))]
  refine integral_congr_ae ?_
  filter_upwards [hW] with z ⟨hz0, hzs⟩
  exact integral_gibbs_replica_average_gaussian_countable x y hxy hx0 hxv hyv C hC (W z) hz0 hzs
    r₀ Φ hΦ

end Product

end ProbabilityTheory
