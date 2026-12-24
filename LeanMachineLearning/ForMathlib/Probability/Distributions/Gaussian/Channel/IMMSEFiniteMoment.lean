/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pratt
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSE

/-!
# The I-MMSE theorem for a prior with a finite second moment

`IMMSE.lean` proves Theorem 14 of Krzakala--Zdeborová for a prior supported in `[-R, R]`. Here
the support assumption is replaced by the book's: a finite second moment. The proof approximates
`(μ, lam)` by `(μ.map (a i), s i)` with `|a i x| ≤ |x|`, `a i x → x` and `s i → lam`, under which
the free entropy and every expectation `𝔼 [φ(x₀, ⟨x⟩)]` of an observable with quadratic growth are
continuous. Taking `a i` to be the truncation to `[-i, i]` transfers the bounded-support theorems;
taking `a i = id` gives continuity in the signal-to-noise ratio.

## Main results

* `ProbabilityTheory.tendsto_scalarChannelFreeEntropy`,
  `ProbabilityTheory.tendsto_integral_scalarChannel_observable`: continuity in the prior and SNR.
* `ProbabilityTheory.hasDerivAt_scalarChannelFreeEntropy_of_integrable_sq`: `F'(lam) = q(lam) / 2`.
* `ProbabilityTheory.scalarChannelMMSE_eq_of_integrable_sq`: `MMSE(lam) = 𝔼 [X²] - q(lam)`.
* `ProbabilityTheory.hasDerivAt_scalarChannelMutualInfo_of_integrable_sq`: the I-MMSE theorem.
* `ProbabilityTheory.convexOn_scalarChannelFreeEntropy_of_integrable_sq`,
  `ProbabilityTheory.concaveOn_scalarChannelMutualInfo_of_integrable_sq`.
* `ProbabilityTheory.scalarChannelFreeEntropy_add_mul_sub_le`,
  `ProbabilityTheory.lipschitzOnWith_scalarChannelFreeEntropy`: supporting lines and the Lipschitz
  constant on `[0, ∞)`.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 7, Section 7.2.5.
* D. Guo, S. Shamai, and S. Verdú, *Mutual information and minimum mean-square error in Gaussian
  channels*, IEEE Trans. Inform. Theory **51** (2005), 1261--1282.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {μ : Measure ℝ} {lam : ℝ}

/-- The scalar channel likelihood is at most `exp (y² / 2)`, uniformly in the signal and SNR. -/
theorem exp_scalarChannelEnergy_le_exp_sq_div_two (hlam : 0 ≤ lam) (x y : ℝ) :
    exp (√lam * x * y - lam * x ^ 2 / 2) ≤ exp (y ^ 2 / 2) := by
  rw [exp_le_exp]
  nlinarith [sq_nonneg (√lam * x - y), sq_sqrt hlam]

private theorem norm_pow_mul_exp_scalarChannelEnergy_le (hlam : 0 ≤ lam) {a x : ℝ}
    (ha : |a| ≤ |x|) (k : ℕ) (y : ℝ) :
    ‖a ^ k * exp (√lam * a * y - lam * a ^ 2 / 2)‖ ≤ |x| ^ k * exp (y ^ 2 / 2) := by
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha k)
    (exp_scalarChannelEnergy_le_exp_sq_div_two hlam _ _) (exp_pos _).le (by positivity)

private theorem integrable_abs_pow [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x => x ^ 2) μ) {k : ℕ} (hk : k ≤ 2) :
    Integrable (fun x => |x| ^ k) μ := by
  refine ((integrable_const 1).add h2).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply, ← sq_abs x]
  interval_cases k <;> nlinarith [abs_nonneg x, sq_nonneg (|x| - 1)]

private theorem integrable_pow_mul_exp_scalarChannelEnergy [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x => x ^ 2) μ) (hlam : 0 ≤ lam) {a : ℝ → ℝ} (ha : Measurable a)
    (hax : ∀ x, |a x| ≤ |x|) {k : ℕ} (hk : k ≤ 2) (y : ℝ) :
    Integrable (fun x => a x ^ k * exp (√lam * a x * y - lam * a x ^ 2 / 2)) μ :=
  ((integrable_abs_pow h2 hk).mul_const _).mono' (by fun_prop)
    (.of_forall fun x => norm_pow_mul_exp_scalarChannelEnergy_le hlam (hax x) k y)

private theorem measurable_scalarChannelMoment (μ : Measure ℝ) [SFinite μ] (lam : ℝ) (k : ℕ) :
    Measurable fun y => Mom[k, μ, lam, y] :=
  (StronglyMeasurable.integral_prod_right' (ν := μ)
    (f := fun q : ℝ × ℝ => q.2 ^ k * exp (√lam * q.2 * q.1 - lam * q.2 ^ 2 / 2))
    (by fun_prop : Measurable _).stronglyMeasurable).measurable

private theorem measurable_scalarChannel_observable (ν : Measure ℝ) [SFinite ν] (t : ℝ)
    {φ : ℝ → ℝ → ℝ} (hφ : Continuous fun q : ℝ × ℝ => φ q.1 q.2) :
    Measurable fun p : ℝ × ℝ => φ p.1 (postMean[ν, t, (√t * p.1 + p.2)]) := by
  have hpm : Measurable fun y => postMean[ν, t, y] := by
    simp_rw [scalarChannelPosteriorMean_eq]
    refine .div ?_ ?_
    · simpa only [pow_one] using measurable_scalarChannelMoment ν t 1
    · simpa only [pow_zero, one_mul] using measurable_scalarChannelMoment ν t 0
  exact hφ.measurable.comp (measurable_fst.prodMk (hpm.comp (by fun_prop)))

/-- Moments of the approximating channels, read on the original prior. -/
private theorem scalarChannelMoment_map {a : ℝ → ℝ} (ha : Measurable a) (k : ℕ) (s y : ℝ) :
    Mom[k, μ.map a, s, y] = ∫ x, a x ^ k * exp (√s * a x * y - s * a x ^ 2 / 2) ∂μ :=
  integral_map ha.aemeasurable (by fun_prop)

/-! ### Bounds for every prior with a finite second moment -/

section SecondMoment

variable [IsProbabilityMeasure μ] (h2 : Integrable (fun x => x ^ 2) μ) (hlam : 0 ≤ lam)
include h2 hlam

private theorem integrable_sq_mul_exp_scalarChannelEnergy (y : ℝ) :
    Integrable (fun x => x ^ 2 * exp (√lam * x * y - lam * x ^ 2 / 2)) μ :=
  integrable_pow_mul_exp_scalarChannelEnergy h2 hlam (a := id) measurable_id (fun _ => le_rfl)
    le_rfl y

private theorem integrable_mul_exp_scalarChannelEnergy_of_sq (y : ℝ) :
    Integrable (fun x => x * exp (√lam * x * y - lam * x ^ 2 / 2)) μ := by
  have := integrable_pow_mul_exp_scalarChannelEnergy h2 hlam (a := id) measurable_id
    (fun _ => le_rfl) one_le_two y
  simpa using this

private theorem integrable_exp_scalarChannelEnergy (y : ℝ) :
    Integrable (fun x => exp (√lam * x * y - lam * x ^ 2 / 2)) μ := by
  have := integrable_pow_mul_exp_scalarChannelEnergy h2 hlam (a := id) measurable_id
    (fun _ => le_rfl) (Nat.zero_le 2) y
  simpa using this

theorem scalarChannelZ_pos_of_integrable_sq (y : ℝ) : 0 < Z[μ, lam, y] :=
  integral_exp_pos (integrable_exp_scalarChannelEnergy h2 hlam y)

/-- `|log Z| ≤ y² / 2 + √lam |y| 𝔼|X| + lam 𝔼 X² / 2`: the upper bound is the pointwise bound on
the likelihood, the lower bound is Jensen's inequality. -/
theorem abs_log_scalarChannelZ_le (y : ℝ) :
    |log (Z[μ, lam, y])| ≤
      y ^ 2 / 2 + √lam * |y| * (∫ x, |x| ∂μ) + lam * (∫ x, x ^ 2 ∂μ) / 2 := by
  have h1 : Integrable (fun x => |x|) μ := by simpa using integrable_abs_pow h2 one_le_two
  have hZ := integrable_exp_scalarChannelEnergy h2 hlam y
  have hZpos : 0 < Z[μ, lam, y] := integral_exp_pos hZ
  have hup : log (Z[μ, lam, y]) ≤ y ^ 2 / 2 := by
    rw [log_le_iff_le_exp hZpos]
    refine (integral_mono hZ (integrable_const _)
      fun x => exp_scalarChannelEnergy_le_exp_sq_div_two hlam x y).trans ?_
    simp
  have hE : Integrable (fun x => √lam * x * y - lam * x ^ 2 / 2) μ := by
    have hx : Integrable (fun x : ℝ => x) μ :=
      h1.mono' (by fun_prop) (.of_forall fun x => le_rfl)
    exact ((hx.const_mul _).mul_const _).sub ((h2.const_mul _).div_const _)
  have hlow : ∫ x, (√lam * x * y - lam * x ^ 2 / 2) ∂μ ≤ log (Z[μ, lam, y]) := by
    rw [le_log_iff_exp_le hZpos]
    exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ (by simp) hE hZ
  have hlow' : -(√lam * |y| * (∫ x, |x| ∂μ) + lam * (∫ x, x ^ 2 ∂μ) / 2) ≤
      ∫ x, (√lam * x * y - lam * x ^ 2 / 2) ∂μ := by
    have hg : Integrable (fun x => -(√lam * |y| * |x| + lam * x ^ 2 / 2)) μ :=
      ((h1.const_mul _).add ((h2.const_mul _).div_const _)).neg
    refine le_of_eq_of_le ?_ (integral_mono hg hE fun x => ?_)
    · rw [integral_neg, integral_add (h1.const_mul _) ((h2.const_mul _).div_const _),
        integral_const_mul, integral_div, integral_const_mul]
    · have : -(|y| * |x|) ≤ x * y := by rw [← abs_mul, mul_comm x]; exact neg_abs_le _
      nlinarith [mul_le_mul_of_nonneg_left this (sqrt_nonneg lam)]
  have hA : 0 ≤ √lam * |y| * (∫ x, |x| ∂μ) + lam * (∫ x, x ^ 2 ∂μ) / 2 := by
    have : 0 ≤ ∫ x, |x| ∂μ := integral_nonneg fun _ => abs_nonneg _
    have : 0 ≤ ∫ x, x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    positivity
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg y]

/-- `⟨x⟩² ≤ ⟨x²⟩` for the posterior of the scalar channel. -/
theorem scalarChannelPosteriorMean_sq_le (y : ℝ) :
    postMean[μ, lam, y] ^ 2 ≤ Mom[2, μ, lam, y] / Z[μ, lam, y] := by
  rw [scalarChannelPosteriorMean_eq]
  have hZ := integrable_exp_scalarChannelEnergy h2 hlam y
  have hZpos : 0 < Z[μ, lam, y] := integral_exp_pos hZ
  have h1 := integrable_mul_exp_scalarChannelEnergy_of_sq h2 hlam y
  have h2' := integrable_sq_mul_exp_scalarChannelEnergy h2 hlam y
  set c := Mom[1, μ, lam, y] / Z[μ, lam, y] with hc
  have h0 : 0 ≤ ∫ x, (x - c) ^ 2 * exp (√lam * x * y - lam * x ^ 2 / 2) ∂μ :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (exp_pos _).le
  have hexp : ∫ x, (x - c) ^ 2 * exp (√lam * x * y - lam * x ^ 2 / 2) ∂μ =
      Mom[2, μ, lam, y] - 2 * c * Mom[1, μ, lam, y] + c ^ 2 * Z[μ, lam, y] := by
    have hsplit (x : ℝ) : (x - c) ^ 2 * exp (√lam * x * y - lam * x ^ 2 / 2) =
        x ^ 2 * exp (√lam * x * y - lam * x ^ 2 / 2) -
          2 * c * (x * exp (√lam * x * y - lam * x ^ 2 / 2)) +
          c ^ 2 * exp (√lam * x * y - lam * x ^ 2 / 2) := by ring
    simp_rw [hsplit, pow_one]
    rw [integral_add _ (hZ.const_mul _), integral_sub h2' (h1.const_mul _), integral_const_mul,
      integral_const_mul]
    exact h2'.sub (h1.const_mul _)
  have hM : Mom[1, μ, lam, y] = c * Z[μ, lam, y] := by rw [hc, div_mul_cancel₀ _ hZpos.ne']
  have := h0.trans_eq hexp
  rw [hM] at this
  rw [le_div_iff₀ hZpos]
  linarith

/-- **Nishimori identity for the second posterior moment:** `𝔼_Y ⟨x²⟩ = 𝔼 [X²]`. -/
theorem integral_scalarChannel_posteriorSecondMoment :
    Integrable (fun p : ℝ × ℝ => Mom[2, μ, lam, (√lam * p.1 + p.2)] /
        Z[μ, lam, (√lam * p.1 + p.2)]) (μ.prod (gaussianReal 0 1)) ∧
      ∫ p : ℝ × ℝ, Mom[2, μ, lam, (√lam * p.1 + p.2)] / Z[μ, lam, (√lam * p.1 + p.2)]
        ∂μ.prod (gaussianReal 0 1) = ∫ x, x ^ 2 ∂μ := by
  set g : ℝ → ℝ := fun y => Mom[2, μ, lam, y] / Z[μ, lam, y] with hg
  have hZm : Measurable fun y => Z[μ, lam, y] := by
    simpa only [pow_zero, one_mul] using measurable_scalarChannelMoment μ lam 0
  have hgm : Measurable g := (measurable_scalarChannelMoment μ lam 2).div hZm
  have hZpos := scalarChannelZ_pos_of_integrable_sq h2 hlam
  have hg0 (y : ℝ) : 0 ≤ g y := div_nonneg
    (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (exp_pos _).le) (hZpos y).le
  have hlin : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g (√lam * p.1 + p.2)) ∂μ.prod (gaussianReal 0 1) =
      ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ := by
    have hw (x : ℝ) : ∫⁻ y, ENNReal.ofReal (exp (√lam * x * y - lam * x ^ 2 / 2))
        ∂gaussianReal 0 1 = 1 := by
      have h := map_prod_gaussianReal_eq_withDensity (Measure.dirac x) hlam
      have h' := congrArg (fun ν : Measure ℝ => ν univ) h
      simp only [Measure.map_apply (by fun_prop : Measurable fun z : ℝ × ℝ => √lam * z.1 + z.2)
        MeasurableSet.univ, preimage_univ, measure_univ, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ, integral_dirac] at h'
      exact h'.symm
    rw [← lintegral_map (f := fun y => ENNReal.ofReal (g y)) hgm.ennreal_ofReal
      (by fun_prop), map_prod_gaussianReal_eq_withDensity μ hlam,
      lintegral_withDensity_eq_lintegral_mul₀ ?_ hgm.ennreal_ofReal.aemeasurable]
    swap
    · exact hZm.ennreal_ofReal.aemeasurable
    have hpt (y : ℝ) : ENNReal.ofReal (Z[μ, lam, y]) * ENNReal.ofReal (g y) =
        ∫⁻ x, ENNReal.ofReal (x ^ 2) *
          ENNReal.ofReal (exp (√lam * x * y - lam * x ^ 2 / 2)) ∂μ := by
      rw [← ENNReal.ofReal_mul (hZpos y).le, hg, mul_div_cancel₀ _ (hZpos y).ne',
        ofReal_integral_eq_lintegral_ofReal (integrable_sq_mul_exp_scalarChannelEnergy h2 hlam y)
          (.of_forall fun x => mul_nonneg (sq_nonneg _) (exp_pos _).le)]
      simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [Pi.mul_apply, hpt]
    rw [lintegral_lintegral_swap (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [lintegral_const_mul _ (by fun_prop), hw, mul_one]
  have hgc : AEStronglyMeasurable (fun p : ℝ × ℝ => g (√lam * p.1 + p.2))
      (μ.prod (gaussianReal 0 1)) := (hgm.comp (by fun_prop)).aestronglyMeasurable
  have hg0' : 0 ≤ᵐ[μ.prod (gaussianReal 0 1)] fun p => g (√lam * p.1 + p.2) :=
    .of_forall fun p => hg0 _
  refine ⟨⟨hgc, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hg0', hlin,
      ← hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _)]
    exact h2.2
  · rw [integral_eq_lintegral_of_nonneg_ae hg0' hgc, hlin,
      ← integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => sq_nonneg _) h2.1]

end SecondMoment

private theorem integral_const_mul_one_add_sq_fst_add [IsProbabilityMeasure μ] (C : ℝ)
    (b : ℝ → ℝ) {W : ℝ × ℝ → ℝ}
    (hb : Integrable (fun p : ℝ × ℝ => b p.1 ^ 2) (μ.prod (gaussianReal 0 1)))
    (hW : Integrable W (μ.prod (gaussianReal 0 1))) :
    ∫ p, C * (1 + b p.1 ^ 2 + W p) ∂μ.prod (gaussianReal 0 1) =
      C * (1 + (∫ x, b x ^ 2 ∂μ) + ∫ p, W p ∂μ.prod (gaussianReal 0 1)) := by
  rw [integral_const_mul, integral_add ((integrable_const 1).fun_add hb) hW,
    integral_add (integrable_const 1) hb, integral_fun_fst (fun x => b x ^ 2)]
  simp

section Approximation

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {a : ι → ℝ → ℝ} {s : ι → ℝ}
  (ha : ∀ i, Measurable (a i)) (hax : ∀ i x, |a i x| ≤ |x|)
  (halim : ∀ x, Tendsto (fun i => a i x) l (𝓝 x))
  (hs : ∀ i, 0 ≤ s i) (hslim : Tendsto s l (𝓝 lam))

variable [IsProbabilityMeasure μ] (h2 : Integrable (fun x => x ^ 2) μ) (hlam : 0 ≤ lam)
include ha hax halim hs hslim h2 hlam

omit hlam in
/-- **Continuity of the posterior moments of order at most two** jointly in the prior, the SNR and
the observation. -/
theorem tendsto_scalarChannelMoment_map {k : ℕ} (hk : k ≤ 2) {y : ι → ℝ} {y₀ : ℝ}
    (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun i => Mom[k, μ.map (a i), s i, y i]) l (𝓝 (Mom[k, μ, lam, y₀])) := by
  simp_rw [scalarChannelMoment_map (ha _)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => |x| ^ k * exp ((|y₀| + 1) ^ 2 / 2))
    (.of_forall fun i => by have := ha i; fun_prop) ?_
    ((integrable_abs_pow h2 hk).mul_const _) (.of_forall fun x => ?_)
  · filter_upwards [hy.abs.eventually_le_const (lt_add_one |y₀|)] with i hi
    refine .of_forall fun x =>
      (norm_pow_mul_exp_scalarChannelEnergy_le (hs i) (hax i x) k _).trans ?_
    have : y i ^ 2 ≤ (|y₀| + 1) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    gcongr
  · exact ((halim x).pow k).mul (((hslim.sqrt.mul (halim x)).mul hy).sub
      ((hslim.mul ((halim x).pow 2)).div_const 2)).rexp

omit hlam in
theorem tendsto_scalarChannelZ_map {y : ι → ℝ} {y₀ : ℝ} (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun i => Z[μ.map (a i), s i, y i]) l (𝓝 (Z[μ, lam, y₀])) := by
  simpa only [pow_zero, one_mul] using
    tendsto_scalarChannelMoment_map ha hax halim hs hslim h2 (k := 0) (Nat.zero_le 2) hy

/-- **Continuity of the posterior mean** jointly in the prior, the SNR and the observation. -/
theorem tendsto_scalarChannelPosteriorMean_map {y : ι → ℝ} {y₀ : ℝ} (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun i => postMean[μ.map (a i), s i, y i]) l (𝓝 (postMean[μ, lam, y₀])) := by
  simp_rw [scalarChannelPosteriorMean_eq]
  have h1 := tendsto_scalarChannelMoment_map ha hax halim hs hslim h2 (k := 1)
    one_le_two hy
  simp only [pow_one] at h1 ⊢
  exact h1.div (tendsto_scalarChannelZ_map ha hax halim hs hslim h2 hy)
    (scalarChannelZ_pos_of_integrable_sq h2 hlam y₀).ne'


omit [l.IsCountablyGenerated] halim hs hslim hlam [IsProbabilityMeasure μ] in
private theorem integrable_sq_comp (i : ι) : Integrable (fun x => a i x ^ 2) μ :=
  h2.mono' (by have := ha i; fun_prop) (.of_forall fun x => by
    simpa [abs_sq] using sq_le_sq.2 (hax i x))

omit [l.IsCountablyGenerated] halim hs hslim hlam [IsProbabilityMeasure μ] in
private theorem integrable_sq_map (i : ι) : Integrable (fun x => x ^ 2) (μ.map (a i)) :=
  (integrable_map_measure (by fun_prop) (ha i).aemeasurable).2 (integrable_sq_comp ha hax h2 i)

omit hs hslim hlam [IsProbabilityMeasure μ] in
private theorem tendsto_integral_sq_map :
    Tendsto (fun i => ∫ x, x ^ 2 ∂μ.map (a i)) l (𝓝 (∫ x, x ^ 2 ∂μ)) := by
  simp_rw [fun i => integral_map (μ := μ) (f := fun x : ℝ => x ^ 2) (ha i).aemeasurable
    (by fun_prop)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => x ^ 2)
    (.of_forall fun i => by have := ha i; fun_prop)
    (.of_forall fun i => .of_forall fun x => ?_) h2 (.of_forall fun x => (halim x).pow 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs x, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hax i x) 2

omit hax halim hs hslim h2 hlam [IsProbabilityMeasure μ] [l.IsCountablyGenerated] in
/-- The joint law of signal and noise of an approximating channel is a push-forward. -/
private theorem integral_map_prod_gaussianReal (i : ι) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    ∫ p, f p ∂(μ.map (a i)).prod (gaussianReal 0 1) =
      ∫ p : ℝ × ℝ, f (a i p.1, p.2) ∂μ.prod (gaussianReal 0 1) := by
  have h : (μ.map (a i)).prod (gaussianReal 0 1) =
      (μ.prod (gaussianReal 0 1)).map (Prod.map (a i) id) := by
    rw [← Measure.map_prod_map _ _ (ha i) measurable_id, Measure.map_id]
  rw [h]
  exact integral_map ((ha i).prodMap measurable_id).aemeasurable hf.aestronglyMeasurable

omit halim hs hslim h2 hlam [IsProbabilityMeasure μ] [l.IsCountablyGenerated] in
/-- Truncating or contracting the signal does not increase a moment. -/
private theorem integral_abs_pow_map_le (i : ι) {k : ℕ} (hk : Integrable (fun x => |x| ^ k) μ) :
    ∫ x, |x| ^ k ∂μ.map (a i) ≤ ∫ x, |x| ^ k ∂μ := by
  have hle (x : ℝ) : |a i x| ^ k ≤ |x| ^ k := pow_le_pow_left₀ (abs_nonneg _) (hax i x) k
  rw [integral_map (ha i).aemeasurable (by fun_prop)]
  refine integral_mono (hk.mono' (by have := ha i; fun_prop) (.of_forall fun x => ?_)) hk hle
  rw [Real.norm_eq_abs, abs_pow, abs_abs]
  exact hle x

omit halim hs hslim hlam [l.IsCountablyGenerated] in
/-- The `log Z` of the approximating channels is dominated uniformly while `s i ≤ lam + 1`. -/
private theorem abs_log_scalarChannelZ_map_le (i : ι) (hsi : 0 ≤ s i) (hi : s i ≤ lam + 1)
    (p : ℝ × ℝ) :
    |log (Z[μ.map (a i), s i, (√(s i) * a i p.1 + p.2)])| ≤
      (√(lam + 1) * |p.1| + |p.2|) ^ 2 / 2 +
        √(lam + 1) * (√(lam + 1) * |p.1| + |p.2|) * (∫ x, |x| ∂μ) +
        (lam + 1) * (∫ x, x ^ 2 ∂μ) / 2 := by
  set S := √(lam + 1) with hS
  have hS0 : 0 ≤ S := sqrt_nonneg _
  have hlam1 : 0 ≤ lam + 1 := hsi.trans hi
  have hy : |√(s i) * a i p.1 + p.2| ≤ S * |p.1| + |p.2| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul (sqrt_le_sqrt hi) (hax i _) (abs_nonneg _) hS0
  have h1 : ∫ x, |x| ∂μ.map (a i) ≤ ∫ x, |x| ∂μ := by
    simpa only [pow_one] using integral_abs_pow_map_le ha hax i (integrable_abs_pow h2 one_le_two)
  have h2' : ∫ x, x ^ 2 ∂μ.map (a i) ≤ ∫ x, x ^ 2 ∂μ := by
    simpa only [sq_abs] using integral_abs_pow_map_le ha hax i (integrable_abs_pow h2 le_rfl)
  refine (abs_log_scalarChannelZ_le (integrable_sq_map ha hax h2 i) hsi _).trans ?_
  have h0 : 0 ≤ ∫ x, |x| ∂μ.map (a i) := integral_nonneg fun _ => abs_nonneg _
  have h0' : 0 ≤ ∫ x, x ^ 2 ∂μ.map (a i) := integral_nonneg fun _ => sq_nonneg _
  have hy2 : (√(s i) * a i p.1 + p.2) ^ 2 ≤ (S * |p.1| + |p.2|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hsS : √(s i) ≤ S := sqrt_le_sqrt hi
  gcongr

omit ha hax halim hs hslim hlam [l.IsCountablyGenerated] in
private theorem integrable_logScalarChannelZ_bound (S m1 c : ℝ) :
    Integrable (fun p : ℝ × ℝ => (S * |p.1| + |p.2|) ^ 2 / 2 +
      S * (S * |p.1| + |p.2|) * m1 + c) (μ.prod (gaussianReal 0 1)) := by
  have h1 : Integrable (fun x => |x|) μ := by simpa using integrable_abs_pow h2 one_le_two
  have hg1 : Integrable (fun z => |z|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).abs
  have hg2 : Integrable (fun z => z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hlin : Integrable (fun p : ℝ × ℝ => S * |p.1| + |p.2|) (μ.prod (gaussianReal 0 1)) :=
    ((h1.comp_fst _).const_mul S).add (hg1.comp_snd _)
  have hsq : Integrable (fun p : ℝ × ℝ => (S * |p.1| + |p.2|) ^ 2)
      (μ.prod (gaussianReal 0 1)) := by
    refine (((h2.comp_fst _).const_mul (2 * S ^ 2)).add ((hg2.comp_snd _).const_mul 2)).mono'
      (by fun_prop) (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_sq, Pi.add_apply, ← sq_abs p.1, ← sq_abs p.2]
    nlinarith [sq_nonneg (S * |p.1| - |p.2|)]
  exact ((hsq.div_const 2).add ((hlin.const_mul S).mul_const m1)).add (integrable_const _)

/-- **Continuity of the free entropy** jointly in the prior and the SNR. -/
theorem tendsto_scalarChannelFreeEntropy :
    Tendsto (fun i => scalarChannelFreeEntropy (μ.map (a i)) (s i)) l
      (𝓝 (scalarChannelFreeEntropy μ lam)) := by
  have hZm (ν : Measure ℝ) [SFinite ν] (t : ℝ) : Measurable fun y => Z[ν, t, y] := by
    simpa only [pow_zero, one_mul] using measurable_scalarChannelMoment ν t 0
  have hfm (ν : Measure ℝ) [SFinite ν] (t : ℝ) :
      Measurable fun p : ℝ × ℝ => log (Z[ν, t, (√t * p.1 + p.2)]) :=
    ((hZm ν t).comp (by fun_prop)).log
  have hF (i : ι) : scalarChannelFreeEntropy (μ.map (a i)) (s i) =
      ∫ p : ℝ × ℝ, log (Z[μ.map (a i), s i, (√(s i) * a i p.1 + p.2)])
        ∂μ.prod (gaussianReal 0 1) := by
    rw [scalarChannelFreeEntropy_def]
    exact integral_map_prod_gaussianReal ha i (hfm (μ.map (a i)) (s i))
  simp_rw [hF]
  rw [scalarChannelFreeEntropy_def]
  set S := √(lam + 1) with hS
  set m1 := ∫ x, |x| ∂μ
  set m2 := ∫ x, x ^ 2 ∂μ
  have hbound := integrable_logScalarChannelZ_bound h2 S m1 ((lam + 1) * m2 / 2)
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun i => by exact
      ((hfm (μ.map (a i)) (s i)).comp (((ha i).comp measurable_fst).prodMk
        measurable_snd)).aestronglyMeasurable) ?_ hbound (.of_forall fun p => ?_)
  · filter_upwards [hslim.eventually_le_const (lt_add_one lam)] with i hi
    refine .of_forall fun p => ?_
    rw [Real.norm_eq_abs]
    exact abs_log_scalarChannelZ_map_le ha hax h2 i (hs i) hi p
  · have hy : Tendsto (fun i => √(s i) * a i p.1 + p.2) l (𝓝 (√lam * p.1 + p.2)) :=
      (hslim.sqrt.mul (halim _)).add_const _
    exact (tendsto_scalarChannelZ_map ha hax halim hs hslim h2 hy).log
      (scalarChannelZ_pos_of_integrable_sq h2 hlam _).ne'

omit halim hs hslim hlam [l.IsCountablyGenerated] in
/-- The Nishimori identity for the second moment of an approximating channel, read on the original
prior. -/
private theorem integral_posteriorSecondMoment_map (i : ι) (hsi : 0 ≤ s i) :
    Integrable (fun p : ℝ × ℝ => Mom[2, μ.map (a i), s i, (√(s i) * a i p.1 + p.2)] /
        Z[μ.map (a i), s i, (√(s i) * a i p.1 + p.2)]) (μ.prod (gaussianReal 0 1)) ∧
      ∫ p : ℝ × ℝ, Mom[2, μ.map (a i), s i, (√(s i) * a i p.1 + p.2)] /
          Z[μ.map (a i), s i, (√(s i) * a i p.1 + p.2)] ∂μ.prod (gaussianReal 0 1) =
        ∫ x, x ^ 2 ∂μ.map (a i) := by
  have h := integral_scalarChannel_posteriorSecondMoment (integrable_sq_map ha hax h2 i) hsi
  have hg : Measurable fun p : ℝ × ℝ => Mom[2, μ.map (a i), s i, (√(s i) * p.1 + p.2)] /
      Z[μ.map (a i), s i, (√(s i) * p.1 + p.2)] := by
    have h0 : Measurable fun y => Z[μ.map (a i), s i, y] := by
      simpa only [pow_zero, one_mul] using measurable_scalarChannelMoment (μ.map (a i)) (s i) 0
    exact ((measurable_scalarChannelMoment _ _ 2).comp (by fun_prop)).div
      (h0.comp (by fun_prop))
  have hmp : MeasurePreserving (Prod.map (a i) id) (μ.prod (gaussianReal 0 1))
      ((μ.map (a i)).prod (gaussianReal 0 1)) :=
    (Measurable.measurePreserving (ha i) μ).prod (.id _)
  exact ⟨hmp.integrable_comp_of_integrable h.1,
    (integral_map_prod_gaussianReal ha i hg).symm.trans h.2⟩

omit hs hslim hlam in
/-- The integrals of the dominating functions `C (1 + a_i² + W_i)` converge when each `W_i` has
integral `∫ a_i²` (the Nishimori identity). -/
private theorem tendsto_integral_observable_bound (C : ℝ) {W : ι → ℝ × ℝ → ℝ}
    {W₀ : ℝ × ℝ → ℝ} (hW : ∀ i, Integrable (W i) (μ.prod (gaussianReal 0 1)))
    (hWeq : ∀ i, ∫ p, W i p ∂μ.prod (gaussianReal 0 1) = ∫ x, x ^ 2 ∂μ.map (a i))
    (hW₀ : Integrable W₀ (μ.prod (gaussianReal 0 1)))
    (hW₀eq : ∫ p, W₀ p ∂μ.prod (gaussianReal 0 1) = ∫ x, x ^ 2 ∂μ) :
    Tendsto (fun i => ∫ p, C * (1 + a i p.1 ^ 2 + W i p) ∂μ.prod (gaussianReal 0 1)) l
      (𝓝 (∫ p, C * (1 + p.1 ^ 2 + W₀ p) ∂μ.prod (gaussianReal 0 1))) := by
  have hx2 (i : ι) : Integrable (fun p : ℝ × ℝ => a i p.1 ^ 2) (μ.prod (gaussianReal 0 1)) :=
    (integrable_sq_comp ha hax h2 i).comp_fst _
  rw [integral_const_mul_one_add_sq_fst_add C (fun x => x) (h2.comp_fst _) hW₀, hW₀eq]
  simp_rw [fun i => integral_const_mul_one_add_sq_fst_add C (a i) (hx2 i) (hW i), hWeq]
  have h := tendsto_integral_sq_map ha hax halim (l := l) h2
  have h' : Tendsto (fun i => ∫ x, a i x ^ 2 ∂μ) l (𝓝 (∫ x, x ^ 2 ∂μ)) :=
    h.congr fun i => integral_map (ha i).aemeasurable (by fun_prop)
  exact ((h'.const_add 1).add h).const_mul C

/-- **Continuity of expected observables with quadratic growth** jointly in the prior and the SNR:
`𝔼 [φ(x₀, ⟨x⟩)]` passes to the limit, by Pratt's lemma with the dominating functions
`C (1 + x₀² + ⟨x²⟩)`. -/
theorem tendsto_integral_scalarChannel_observable {φ : ℝ → ℝ → ℝ}
    (hφ : Continuous fun q : ℝ × ℝ => φ q.1 q.2) {C : ℝ}
    (hC : ∀ x m, |φ x m| ≤ C * (1 + x ^ 2 + m ^ 2)) :
    Tendsto (fun i => ∫ p : ℝ × ℝ,
        φ p.1 (postMean[μ.map (a i), s i, (√(s i) * p.1 + p.2)])
          ∂(μ.map (a i)).prod (gaussianReal 0 1)) l
      (𝓝 (∫ p : ℝ × ℝ, φ p.1 (postMean[μ, lam, (√lam * p.1 + p.2)])
        ∂μ.prod (gaussianReal 0 1))) := by
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0 0); simpa using this
  have hfm (ν : Measure ℝ) [SFinite ν] (t : ℝ) :=
    measurable_scalarChannel_observable ν t hφ
  have hF (i : ι) : ∫ p : ℝ × ℝ, φ p.1 (postMean[μ.map (a i), s i, (√(s i) * p.1 + p.2)])
        ∂(μ.map (a i)).prod (gaussianReal 0 1) =
      ∫ p : ℝ × ℝ, φ (a i p.1) (postMean[μ.map (a i), s i, (√(s i) * a i p.1 + p.2)])
        ∂μ.prod (gaussianReal 0 1) :=
    integral_map_prod_gaussianReal ha i (hfm (μ.map (a i)) (s i))
  simp_rw [hF]
  set V : ι → ℝ × ℝ → ℝ := fun i p =>
    Mom[2, μ.map (a i), s i, (√(s i) * a i p.1 + p.2)] /
      Z[μ.map (a i), s i, (√(s i) * a i p.1 + p.2)] with hV
  set V₀ : ℝ × ℝ → ℝ := fun p =>
    Mom[2, μ, lam, (√lam * p.1 + p.2)] / Z[μ, lam, (√lam * p.1 + p.2)] with hV₀
  have hVint (i : ι) : Integrable (V i) (μ.prod (gaussianReal 0 1)) ∧
      ∫ p, V i p ∂μ.prod (gaussianReal 0 1) = ∫ x, x ^ 2 ∂μ.map (a i) :=
    integral_posteriorSecondMoment_map ha hax h2 i (hs i)
  have hV₀int := integral_scalarChannel_posteriorSecondMoment h2 hlam
  have hx2 (i : ι) : Integrable (fun p : ℝ × ℝ => a i p.1 ^ 2) (μ.prod (gaussianReal 0 1)) :=
    (integrable_sq_comp ha hax h2 i).comp_fst _
  have hy (p : ℝ × ℝ) :
      Tendsto (fun i => √(s i) * a i p.1 + p.2) l (𝓝 (√lam * p.1 + p.2)) :=
    (hslim.sqrt.mul (halim _)).add_const _
  have hVlim (p : ℝ × ℝ) : Tendsto (fun i => V i p) l (𝓝 (V₀ p)) :=
    (tendsto_scalarChannelMoment_map ha hax halim hs hslim h2 le_rfl (hy p)).div
      (tendsto_scalarChannelZ_map ha hax halim hs hslim h2 (hy p))
      (scalarChannelZ_pos_of_integrable_sq h2 hlam _).ne'
  refine tendsto_integral_of_norm_le_of_tendsto_integral
    (G := fun i p => C * (1 + a i p.1 ^ 2 + V i p))
    (g := fun p => C * (1 + p.1 ^ 2 + V₀ p))
    (.of_forall fun i => by
      exact ((hfm (μ.map (a i)) (s i)).comp (((ha i).comp measurable_fst).prodMk
        measurable_snd)).aestronglyMeasurable)
    (.of_forall fun i => (((integrable_const 1).add (hx2 i)).add (hVint i).1).const_mul C)
    ((((integrable_const 1).add (h2.comp_fst _)).add hV₀int.1).const_mul C)
    (.of_forall fun i => .of_forall fun p => ?_) (.of_forall fun p => ?_)
    (.of_forall fun p => (((halim _).pow 2).const_add 1 |>.add (hVlim p)).const_mul C) ?_
  · refine (hC _ _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC0)
    exact scalarChannelPosteriorMean_sq_le (integrable_sq_map ha hax h2 i) (hs i) _
  · exact (hφ.tendsto (p.1, postMean[μ, lam, (√lam * p.1 + p.2)])).comp
      ((halim _).prodMk_nhds
        (tendsto_scalarChannelPosteriorMean_map ha hax halim hs hslim h2 hlam (hy p)))
  · exact tendsto_integral_observable_bound ha hax halim h2 C (fun i => (hVint i).1)
      (fun i => (hVint i).2) hV₀int.1 hV₀int.2

end Approximation


/-! ### The bounded-support theorems pass to the limit -/

/-- The truncation of the signal to `[-n, n]`. -/
private def truncation (n : ℕ) (x : ℝ) : ℝ := max (-(n : ℝ)) (min (n : ℝ) x)

private theorem measurable_truncation (n : ℕ) : Measurable (truncation n) :=
  measurable_const.max (measurable_const.min measurable_id)

private theorem abs_truncation_le (n : ℕ) (x : ℝ) : |truncation n x| ≤ |x| := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  refine abs_le.2 ⟨le_max_of_le_right (le_min (le_trans (by simp) hn)
    (neg_abs_le x)), max_le (le_trans (by simp) (abs_nonneg x))
    ((min_le_right _ _).trans (le_abs_self x))⟩

private theorem tendsto_truncation (x : ℝ) :
    Tendsto (fun n => truncation n x) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |x|] with n hn
  obtain ⟨h1, h2⟩ := abs_le.1 hn
  rw [truncation, min_eq_right h2, max_eq_right h1]

private theorem ae_abs_le_map_truncation (μ : Measure ℝ) (n : ℕ) :
    ∀ᵐ x ∂(μ.map (truncation n)), |x| ≤ (n : ℝ) := by
  refine (ae_map_iff (measurable_truncation n).aemeasurable
    (measurableSet_le measurable_norm measurable_const)).2 (.of_forall fun x => ?_)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

section Limit

variable [IsProbabilityMeasure μ] (h2 : Integrable (fun x => x ^ 2) μ)
include h2

omit [IsProbabilityMeasure μ] h2 in
private theorem tendsto_max_zero_nhdsWithin {t₀ : ℝ} :
    Tendsto (fun t => max t 0) (𝓝[Ici 0] t₀) (𝓝 t₀) :=
  (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr'
    (eventually_nhdsWithin_of_forall fun _ ht => (max_eq_left (mem_Ici.1 ht)).symm)

/-- The free entropy is continuous in the SNR on `[0, ∞)`. -/
theorem continuousOn_scalarChannelFreeEntropy_of_integrable_sq :
    ContinuousOn (scalarChannelFreeEntropy μ) (Ici 0) := fun t₀ ht₀ => by
  have h := tendsto_scalarChannelFreeEntropy (μ := μ) (l := 𝓝[Ici 0] t₀) (a := fun _ => id)
    (s := fun t => max t 0) (lam := t₀) (fun _ => measurable_id) (fun _ _ => le_rfl)
    (fun _ => tendsto_const_nhds) (fun _ => le_max_right _ _)
    tendsto_max_zero_nhdsWithin h2 ht₀
  simp only [Measure.map_id] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
  rw [max_eq_left (mem_Ici.1 ht)]

/-- The overlap is continuous in the SNR on `[0, ∞)`. -/
theorem continuousOn_scalarChannelOverlap_of_integrable_sq :
    ContinuousOn (scalarChannelOverlap μ) (Ici 0) := fun t₀ ht₀ => by
  have h := tendsto_integral_scalarChannel_observable (μ := μ) (l := 𝓝[Ici 0] t₀)
    (a := fun _ => id) (s := fun t => max t 0) (lam := t₀) (fun _ => measurable_id)
    (fun _ _ => le_rfl) (fun _ => tendsto_const_nhds) (fun _ => le_max_right _ _)
    tendsto_max_zero_nhdsWithin h2 ht₀ (φ := fun _ m => m ^ 2) (by fun_prop) (C := 1)
    (fun x m => by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg x])
  simp only [Measure.map_id, ← scalarChannelOverlap_def] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
  rw [max_eq_left (mem_Ici.1 ht)]

/-- `q ≤ 𝔼 [X²]`. -/
theorem scalarChannelOverlap_le_of_integrable_sq {t : ℝ} (ht : 0 ≤ t) :
    scalarChannelOverlap μ t ≤ ∫ x, x ^ 2 ∂μ := by
  have h := integral_scalarChannel_posteriorSecondMoment h2 ht
  rw [scalarChannelOverlap_def, ← h.2]
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) h.1
    (.of_forall fun p => scalarChannelPosteriorMean_sq_le h2 ht _)

omit h2 in
theorem scalarChannelOverlap_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ scalarChannelOverlap μ t := by
  rw [scalarChannelOverlap_def]
  exact integral_nonneg fun _ => sq_nonneg _

private theorem tendsto_scalarChannelFreeEntropy_truncation {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => scalarChannelFreeEntropy (μ.map (truncation n)) t) atTop
      (𝓝 (scalarChannelFreeEntropy μ t)) :=
  tendsto_scalarChannelFreeEntropy (s := fun _ => t) measurable_truncation abs_truncation_le
    tendsto_truncation (fun _ => ht) tendsto_const_nhds h2 ht

private theorem tendsto_observable_truncation {t : ℝ} (ht : 0 ≤ t) {φ : ℝ → ℝ → ℝ}
    (hφ : Continuous fun q : ℝ × ℝ => φ q.1 q.2) {C : ℝ}
    (hC : ∀ x m, |φ x m| ≤ C * (1 + x ^ 2 + m ^ 2)) :
    Tendsto (fun n => ∫ p : ℝ × ℝ,
        φ p.1 (postMean[μ.map (truncation n), t, (√t * p.1 + p.2)])
          ∂(μ.map (truncation n)).prod (gaussianReal 0 1)) atTop
      (𝓝 (∫ p : ℝ × ℝ, φ p.1 (postMean[μ, t, (√t * p.1 + p.2)])
        ∂μ.prod (gaussianReal 0 1))) :=
  tendsto_integral_scalarChannel_observable (s := fun _ => t) measurable_truncation
    abs_truncation_le tendsto_truncation (fun _ => ht) tendsto_const_nhds h2 ht hφ hC

private theorem tendsto_scalarChannelOverlap_truncation {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => scalarChannelOverlap (μ.map (truncation n)) t) atTop
      (𝓝 (scalarChannelOverlap μ t)) := by
  simp_rw [scalarChannelOverlap_def]
  exact tendsto_observable_truncation h2 ht (φ := fun _ m => m ^ 2) (by fun_prop) (C := 1)
    fun x m => by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg x]

/-- The integrated form `F(c) - F(b) = ∫_b^c q / 2` of (7.43). -/
theorem scalarChannelFreeEntropy_sub_eq_integral_overlap {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    scalarChannelFreeEntropy μ c - scalarChannelFreeEntropy μ b =
      ∫ t in b..c, scalarChannelOverlap μ t / 2 := by
  have hpos : uIcc b c ⊆ Ioi 0 := fun t ht => (lt_min hb hc).trans_le ht.1
  have hsq (n : ℕ) : Integrable (fun x => x ^ 2) (μ.map (truncation n)) := by
    refine (integrable_map_measure (by fun_prop) (measurable_truncation n).aemeasurable).2
      (h2.mono' (by have := measurable_truncation n; fun_prop) (.of_forall fun x => ?_))
    rw [Function.comp_apply, Real.norm_eq_abs, abs_sq]
    exact sq_le_sq.2 (abs_truncation_le n x)
  have hcont (n : ℕ) : ContinuousOn (fun t => scalarChannelOverlap (μ.map (truncation n)) t / 2)
      (uIcc b c) :=
    ((continuousOn_scalarChannelOverlap_of_integrable_sq (hsq n)).mono
      (hpos.trans Ioi_subset_Ici_self)).div_const 2
  have hn (n : ℕ) : ∫ t in b..c, scalarChannelOverlap (μ.map (truncation n)) t / 2 =
      scalarChannelFreeEntropy (μ.map (truncation n)) c -
        scalarChannelFreeEntropy (μ.map (truncation n)) b :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
      hasDerivAt_scalarChannelFreeEntropy (ae_abs_le_map_truncation μ n) (hpos ht))
      (hcont n).intervalIntegrable
  refine tendsto_nhds_unique ((tendsto_scalarChannelFreeEntropy_truncation h2 hc.le).sub
    (tendsto_scalarChannelFreeEntropy_truncation h2 hb.le)) ?_
  simp_rw [← hn]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => (∫ x, x ^ 2 ∂μ) / 2)
    (.of_forall fun n => ((hcont n).mono uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc)
    (.of_forall fun n => .of_forall fun t ht => ?_) intervalIntegrable_const
    (.of_forall fun t ht => (tendsto_scalarChannelOverlap_truncation h2
      (le_of_lt (hpos (uIoc_subset_uIcc ht)))).div_const 2)
  have ht0 : 0 ≤ t := le_of_lt (hpos (uIoc_subset_uIcc ht))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (scalarChannelOverlap_nonneg _ _) zero_le_two)]
  refine div_le_div_of_nonneg_right
    ((scalarChannelOverlap_le_of_integrable_sq (hsq n) ht0).trans ?_) zero_le_two
  rw [integral_map (measurable_truncation n).aemeasurable (by fun_prop)]
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) h2
    (.of_forall fun x => sq_le_sq.2 (abs_truncation_le n x))

/-- **`F'(lam) = q(lam) / 2`** (7.43) for every prior with a finite second moment. -/
theorem hasDerivAt_scalarChannelFreeEntropy_of_integrable_sq (hlam : 0 < lam) :
    HasDerivAt (scalarChannelFreeEntropy μ) (scalarChannelOverlap μ lam / 2) lam := by
  have hb : 0 < lam / 2 := half_pos hlam
  have hcont : ContinuousOn (fun t => scalarChannelOverlap μ t / 2) (Ioi 0) :=
    ((continuousOn_scalarChannelOverlap_of_integrable_sq h2).mono
      Ioi_subset_Ici_self).div_const 2
  have hpos : uIcc (lam / 2) lam ⊆ Ioi 0 := fun t ht => (lt_min hb hlam).trans_le ht.1
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hcont.mono hpos).intervalIntegrable
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi lam hlam)
    (hcont.continuousAt (Ioi_mem_nhds hlam))
  refine (hd.const_add (scalarChannelFreeEntropy μ (lam / 2))).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hlam] with t ht
  rw [← scalarChannelFreeEntropy_sub_eq_integral_overlap h2 hb ht, add_sub_cancel]

/-- **Nishimori identity** `𝔼 [x₀ ⟨x⟩] = 𝔼 [⟨x⟩²]` for every prior with a finite second moment. -/
theorem integral_mul_scalarChannelPosteriorMean_eq_overlap_of_integrable_sq (hlam : 0 ≤ lam) :
    ∫ p : ℝ × ℝ, p.1 * postMean[μ, lam, (√lam * p.1 + p.2)] ∂μ.prod (gaussianReal 0 1) =
      scalarChannelOverlap μ lam := by
  refine tendsto_nhds_unique (tendsto_observable_truncation h2 hlam (φ := fun x m => x * m)
    (by fun_prop) (C := 1) fun x m => ?_) ?_
  · rw [abs_mul, ← sq_abs x, ← sq_abs m]
    nlinarith [sq_nonneg (|x| - |m|), abs_nonneg x, abs_nonneg m]
  · exact (tendsto_scalarChannelOverlap_truncation h2 hlam).congr fun n =>
      (integral_mul_scalarChannelPosteriorMean_eq_overlap
        (ae_abs_le_map_truncation μ n) hlam).symm

/-- `MMSE(lam) = 𝔼 [X²] - q(lam)` for every prior with a finite second moment. -/
theorem scalarChannelMMSE_eq_of_integrable_sq (hlam : 0 ≤ lam) :
    scalarChannelMMSE μ lam = (∫ x, x ^ 2 ∂μ) - scalarChannelOverlap μ lam := by
  have h1 : Tendsto (fun n => scalarChannelMMSE (μ.map (truncation n)) lam) atTop
      (𝓝 (scalarChannelMMSE μ lam)) := by
    simp_rw [scalarChannelMMSE_def]
    refine tendsto_observable_truncation h2 hlam (φ := fun x m => (x - m) ^ 2)
      (by fun_prop) (C := 2) fun x m => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (x + m)]
  have h3 := tendsto_integral_sq_map (μ := μ) (l := atTop) measurable_truncation
    abs_truncation_le tendsto_truncation h2
  refine tendsto_nhds_unique h1 ((h3.sub (tendsto_scalarChannelOverlap_truncation h2 hlam)).congr
    fun n => (scalarChannelMMSE_eq (ae_abs_le_map_truncation μ n) hlam).symm)

/-- **The I-MMSE theorem** (Theorem 14, (7.42)) for every prior with a finite second moment. -/
theorem hasDerivAt_scalarChannelMutualInfo_of_integrable_sq (hlam : 0 < lam) :
    HasDerivAt (scalarChannelMutualInfo μ) (scalarChannelMMSE μ lam / 2) lam := by
  have h := (((hasDerivAt_id lam).mul_const (∫ x, x ^ 2 ∂μ)).div_const 2).sub
    (hasDerivAt_scalarChannelFreeEntropy_of_integrable_sq h2 hlam)
  refine (h.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
  · rw [scalarChannelMutualInfo_def, Pi.sub_apply, id_eq]
  · rw [scalarChannelMMSE_eq_of_integrable_sq h2 hlam.le]
    ring

/-- Convexity of the free entropy (Exercise 7.3) for every prior with a finite second moment. -/
theorem convexOn_scalarChannelFreeEntropy_of_integrable_sq :
    ConvexOn ℝ (Ioi 0) (scalarChannelFreeEntropy μ) := by
  refine ⟨convex_Ioi 0, fun x hx y hy α β hα hβ hαβ => ?_⟩
  have hz := convex_Ioi (0 : ℝ) hx hy hα hβ hαβ
  have ht (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :=
    tendsto_scalarChannelFreeEntropy_truncation h2 (le_of_lt ht)
  exact le_of_tendsto_of_tendsto' (ht _ hz) (((ht x hx).const_smul α).add ((ht y hy).const_smul β))
    fun n => (convexOn_scalarChannelFreeEntropy (ae_abs_le_map_truncation μ n)).2 hx hy hα hβ hαβ

/-- Concavity of the mutual information (Exercise 7.3) for every prior with a finite second
moment. -/
theorem concaveOn_scalarChannelMutualInfo_of_integrable_sq :
    ConcaveOn ℝ (Ioi 0) (scalarChannelMutualInfo μ) := by
  have hlin : ConcaveOn ℝ (Ioi 0) fun t : ℝ => t * (∫ x, x ^ 2 ∂μ) / 2 := by
    refine ⟨convex_Ioi 0, fun x _ y _ α β _ _ _ => le_of_eq ?_⟩
    simp only [smul_eq_mul]
    ring
  exact (hlin.sub (convexOn_scalarChannelFreeEntropy_of_integrable_sq h2)).congr
    fun t _ => (scalarChannelMutualInfo_def μ t).symm

/-- **Supporting lines of the free entropy**: `F(s) + q(s) / 2 * (t - s) ≤ F(t)` for all `s, t ≥ 0`,
also at the end point `0`. -/
theorem scalarChannelFreeEntropy_add_mul_sub_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    scalarChannelFreeEntropy μ s + scalarChannelOverlap μ s / 2 * (t - s) ≤
      scalarChannelFreeEntropy μ t := by
  have hF := continuousOn_scalarChannelFreeEntropy_of_integrable_sq h2
  have hq := continuousOn_scalarChannelOverlap_of_integrable_sq h2
  have hcl : closure (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) = Ici 0 ×ˢ Ici 0 := by
    rw [closure_prod_eq, closure_Ioi]
  have hm₁ : MapsTo Prod.fst (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (Ici 0) := fun _ h => h.1
  have hm₂ : MapsTo Prod.snd (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (Ici 0) := fun _ h => h.2
  refine le_on_closure (s := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (f := fun p : ℝ × ℝ =>
    scalarChannelFreeEntropy μ p.1 + scalarChannelOverlap μ p.1 / 2 * (p.2 - p.1))
    (g := fun p => scalarChannelFreeEntropy μ p.2) (fun p hp => ?_) ?_ ?_ (x := (s, t))
    (hcl ▸ ⟨hs, ht⟩)
  · have hc := convexOn_scalarChannelFreeEntropy_of_integrable_sq h2
    have hd := hasDerivAt_scalarChannelFreeEntropy_of_integrable_sq h2 hp.1
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · have h1 := hc.le_slope_of_hasDerivAt hp.1 hp.2 h hd
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
      linarith
    · simp [h]
    · have h1 := hc.slope_le_of_hasDerivAt hp.2 hp.1 h hd
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
      linarith
  · rw [hcl]
    exact (hF.comp continuousOn_fst hm₁).add (((hq.comp continuousOn_fst hm₁).div_const 2).mul
      (continuousOn_snd.sub continuousOn_fst))
  · rw [hcl]
    exact hF.comp continuousOn_snd hm₂

/-- The free entropy is Lipschitz on `[0, ∞)` with constant `𝔼 [X²] / 2`. -/
theorem lipschitzOnWith_scalarChannelFreeEntropy :
    LipschitzOnWith (Real.toNNReal ((∫ x, x ^ 2 ∂μ) / 2)) (scalarChannelFreeEntropy μ) (Ici 0) := by
  refine LipschitzOnWith.of_le_add_mul' _ fun s hs t ht => ?_
  have h := scalarChannelFreeEntropy_add_mul_sub_le h2 hs ht
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self (s - t))
    (div_nonneg (scalarChannelOverlap_nonneg μ s) zero_le_two)
  have h3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (scalarChannelOverlap_le_of_integrable_sq h2 hs) zero_le_two) (abs_nonneg (s - t))
  rw [Real.dist_eq]
  linarith

end Limit

end ProbabilityTheory
