/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.OneAddPow
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiLevyConvergence
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Fluctuations
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Asymptotics
public import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
public import TauCeti.Probability.Moments.Variance

/-!
# Width, depth, and double-scaling limits

Moment limits and weak convergence are separate declarations.  In particular, the weak Gaussian
limit is not inferred merely from convergence of every fixed moment.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal Topology

namespace NeuralNetwork.DeepLinear

/-- Equal-width correction for a network with `depth` weight layers. -/
def equalWidthCorrection (m width depth : ℕ) : ℝ :=
  widthMomentFactor m width ^ (depth - 1)

/-- Product law of independent centered Gaussian output coordinates, bundled as a probability
measure. -/
def iidGaussianProbabilityMeasure (n : ℕ) (v : ℝ≥0) : ProbabilityMeasure (Fin n → ℝ) :=
  ⟨Measure.pi (fun _ : Fin n => gaussianReal 0 v), inferInstance⟩

/-- The defining formula of `equalWidthCorrection`, for rewriting. -/
theorem equalWidthCorrection_def (m width depth : ℕ) :
    equalWidthCorrection m width depth = widthMomentFactor m width ^ (depth - 1) := rfl

/-- The width factor tends to one as the width grows. -/
theorem tendsto_widthMomentFactor_atTop (m : ℕ) :
    Tendsto (widthMomentFactor m) atTop (nhds 1) := by
  have h (s : ℕ) : Tendsto (fun n : ℕ => 1 + (2 * s : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 * s : ℝ)).const_add 1
  simpa only [← widthMomentFactor_def, Finset.prod_const_one] using
    tendsto_finsetProd (Finset.range m) fun s _ => h s

/-- For moments of order at least four, the width factor is strictly larger than one. -/
theorem one_lt_widthMomentFactor {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n) :
    1 < widthMomentFactor m n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  induction m, hm using Nat.le_induction with
  | base =>
    rw [widthMomentFactor_two]
    linarith [div_pos two_pos hn']
  | succ m _ ih =>
    rw [widthMomentFactor_def, Finset.prod_range_succ, ← widthMomentFactor_def]
    exact one_lt_mul_of_lt_of_le ih (le_add_of_nonneg_right (by positivity))

/-- At fixed depth, every equal-width correlator amplitude approaches its Gaussian value.

Informal proof: each factor in `widthMomentFactor m n` tends to one, hence its fixed power tends to
one.  Multiply by the fixed two-point amplitude.  This is also an immediate consequence of
`widthMomentFactor_sub_linear_isBigO`.  Source: `docs/Renormalization.md`, Section
`sec:solution_DLN`, `eq:deep-linear-higher-order-gaussian-limit`.
-/
theorem tendsto_equalWidth_correlatorAmplitude (m depth : ℕ) (G2 : ℝ) :
    Tendsto (fun width : ℕ => equalWidthCorrection m width depth * G2 ^ m)
      atTop (nhds (G2 ^ m)) := by
  simpa [equalWidthCorrection_def] using
    ((tendsto_widthMomentFactor_atTop m).pow (depth - 1)).mul_const (G2 ^ m)

/-- The characteristic function of a product of equal centred Gaussian laws. -/
private lemma charFun_pi_gaussianReal {n : ℕ} (v : ℝ≥0) (t : EuclideanSpace ℝ (Fin n)) :
    charFun ((Measure.pi fun _ : Fin n => gaussianReal 0 v).map (WithLp.toLp 2)) t =
      Real.exp (-((v : ℝ) * (‖t‖ ^ 2 / 2))) := by
  rw [charFun_pi]
  simp only [charFun_gaussianReal, ← Complex.exp_sum, Complex.ofReal_exp]
  congr 1
  simp only [EuclideanSpace.real_norm_sq_eq]
  push_cast
  simp only [mul_zero, zero_mul, zero_sub, Finset.sum_neg_distrib, Finset.sum_div,
    Finset.mul_sum, mul_div_assoc]

/-- After one fresh layer of width `k`, the normalized energy deviates from its mean by at most
its standard deviation `Cw * Q(x) * √(2 / k)`, on average. -/
theorem integral_abs_normalizedEnergy_sub_oneLayerOutputLaw_le {dIn k : ℕ} (Cw : ℝ≥0)
    (x : Fin dIn → ℝ) (hk : 0 < k) :
    ∫ y : Fin k → ℝ, |NeuralNetwork.normalizedEnergy y - Cw * NeuralNetwork.normalizedEnergy x|
        ∂oneLayerOutputLaw (ι := Fin dIn) (κ := Fin k) Cw x ≤
      Cw * NeuralNetwork.normalizedEnergy x * √(2 / k) := by
  have hvar := variance_normalizedEnergy (.output : MLPShape dIn k) Cw x hk
    (by simp [MLPShape.hiddenWidths, MLPShape.widths])
  have hmom (m : ℕ) := integrable_and_integral_normalizedEnergy_pow (.output : MLPShape dIn k)
    Cw m hk (by simp [MLPShape.hiddenWidths, MLPShape.widths]) x
  have hnil : (.output : MLPShape dIn k).hiddenWidths = [] := by
    simp [MLPShape.hiddenWidths, MLPShape.widths]
  have : IsProbabilityMeasure ((.output : MLPShape dIn k).deepLinearOutputLaw Cw x) :=
    ((.output : MLPShape dIn k).deepLinearOutputProbabilityMeasure Cw x).property
  have h := TauCeti.integral_abs_sub_integral_le_sqrt_variance
    ((memLp_two_iff_integrable_sq (by fun_prop)).2 (hmom 2).1)
  have hmean := (hmom 1).2
  simp only [pow_one, hnil, correlatorAmplitude_def, hiddenWidthCorrection_nil, List.length_nil,
    zero_add, widthMomentFactor_one, mul_one] at hmean
  rw [hvar, hmean, hnil, hiddenWidthCorrection_nil, one_mul, widthMomentFactor_two,
    add_sub_cancel_left, twoPointAmplitude_def, List.length_nil, zero_add, pow_one,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg Cw.coe_nonneg
      (NeuralNetwork.normalizedEnergy_nonneg x)), mul_comm (√_)] at h
  exact h

/-- Averaging a perturbed exponential of a random nonnegative energy `V`: if
`A = exp (-(a * V))` up to an error `a * V * s`, then `∫ A = exp (-(a * ∫ V))` up to the
error `a * ((∫ V) * s + ∫ |V - ∫ V|)`. -/
private lemma norm_integral_sub_exp_neg_le {Y : Type*} [MeasurableSpace Y] {γ : Measure Y}
    [IsProbabilityMeasure γ] {A : Y → ℂ} {V : Y → ℝ} {a s v : ℝ}
    (hA : AEStronglyMeasurable A γ) (hV : Integrable V γ) (hV0 : ∀ y, 0 ≤ V y) (ha : 0 ≤ a)
    (hv : ∫ y, V y ∂γ = v) (h : ∀ y, ‖A y - Real.exp (-(a * V y))‖ ≤ a * V y * s) :
    ‖∫ y, A y ∂γ - Real.exp (-(a * v))‖ ≤ a * (v * s + ∫ y, |V y - v| ∂γ) := by
  have hv0 : 0 ≤ v := hv ▸ integral_nonneg hV0
  have hdev : Integrable (fun y => |V y - v|) γ := (hV.sub (integrable_const v)).abs
  have hg : Integrable (fun y => a * V y * s + a * |V y - v|) γ :=
    ((hV.const_mul a).mul_const s).add (hdev.const_mul a)
  have hpt (y : Y) : ‖A y - Real.exp (-(a * v))‖ ≤ a * V y * s + a * |V y - v| := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Real.exp (-(a * V y)) : ℂ) _).trans
      (add_le_add (h y) ?_)
    have hexp := Real.abs_exp_sub_exp_le (neg_nonpos.2 (mul_nonneg ha (hV0 y)))
      (neg_nonpos.2 (mul_nonneg ha hv0))
    have hdiff : |-(a * V y) - -(a * v)| = a * |V y - v| := by
      rw [neg_sub_neg, ← mul_sub, abs_mul, abs_of_nonneg ha, abs_sub_comm]
    rw [Real.exp_zero, one_mul, hdiff] at hexp
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hAint : Integrable A γ := by
    have h' : Integrable (fun y => A y - Real.exp (-(a * v))) γ :=
      hg.mono' (hA.sub aestronglyMeasurable_const) (ae_of_all _ hpt)
    exact (h'.add (integrable_const (Real.exp (-(a * v)) : ℂ))).congr
      (ae_of_all _ fun y => sub_add_cancel _ _)
  have hint : ∫ y, A y ∂γ - Real.exp (-(a * v)) = ∫ y, (A y - Real.exp (-(a * v))) ∂γ := by
    rw [integral_sub hAint (integrable_const _)]
    simp
  rw [hint]
  refine (norm_integral_le_of_norm_le hg (ae_of_all _ hpt)).trans_eq ?_
  rw [integral_add ((hV.const_mul a).mul_const s) (hdev.const_mul a), integral_mul_const,
    integral_const_mul, integral_const_mul, hv]
  ring

/-- The characteristic function of the output law varies measurably with the input. -/
private lemma measurable_charFun_outputLaw {k dOut : ℕ} (S : MLPShape k dOut) (Cw : ℝ≥0)
    (t : EuclideanSpace ℝ (Fin dOut)) :
    Measurable fun y => charFun ((S.deepLinearOutputLaw Cw y).map (WithLp.toLp 2)) t := by
  simp only [charFun_apply]
  exact ((by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin dOut) =>
    Complex.exp (inner ℝ z t * Complex.I)).stronglyMeasurable.integral_kernel
      (κ := ⟨_, (Measure.measurable_map _ (by fun_prop)).comp
        (measurable_deepLinearOutputLaw_kernel S Cw)⟩)).measurable

/-- Conditioning on the first hidden layer, for characteristic functions. -/
private lemma charFun_map_deepLinearOutputLaw_hidden {dIn k dOut : ℕ} (tail : MLPShape k dOut)
    (Cw : ℝ≥0) (x : Fin dIn → ℝ) (t : EuclideanSpace ℝ (Fin dOut)) :
    charFun (((MLPShape.hidden tail : MLPShape dIn dOut).deepLinearOutputLaw Cw x).map
        (WithLp.toLp 2)) t =
      ∫ y, charFun ((tail.deepLinearOutputLaw Cw y).map (WithLp.toLp 2)) t
        ∂oneLayerOutputLaw (ι := Fin dIn) (κ := Fin k) Cw x := by
  have hmeas : Measurable (WithLp.toLp 2 : (Fin dOut → ℝ) → EuclideanSpace ℝ (Fin dOut)) := by
    fun_prop
  have hexp : Measurable fun z : EuclideanSpace ℝ (Fin dOut) =>
      Complex.exp (inner ℝ z t * Complex.I) := by fun_prop
  have hprob : IsProbabilityMeasure
      ((MLPShape.hidden tail : MLPShape dIn dOut).deepLinearOutputLaw Cw x) :=
    ((MLPShape.hidden tail : MLPShape dIn dOut).deepLinearOutputProbabilityMeasure Cw x).property
  simp only [charFun_apply, integral_map hmeas.aemeasurable hexp.aestronglyMeasurable]
  rw [deepLinearOutputLaw_hidden_eq_bind] at hprob ⊢
  refine Measure.integral_comp (κ := ⟨_, measurable_deepLinearOutputLaw_kernel tail Cw⟩) ?_
  refine Integrable.of_bound (hexp.comp hmeas).aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
  exact (Complex.norm_exp_ofReal_mul_I _).le

/-- **Gaussian approximation of a deep linear network at finite width.** The characteristic
function of the output law differs from that of the limiting Gaussian law
`N(0, Cw ^ L * Q(x) * I)` by at most `Cw ^ L * Q(x) * ‖t‖ ^ 2 / 2 * ∑ √(2 / n)`, where the sum is
over the hidden widths.

Proof: induction over the shape. Given the first hidden layer `y`, the induction hypothesis
compares the output law with the Gaussian law of variance `Cw ^ (L - 1) * Q(y)`. Since `exp` is
1-Lipschitz on the negative half-line, replacing `Q(y)` by its mean `Cw * Q(x)` costs the mean
absolute deviation of `Q(y)`, which is at most `Cw * Q(x) * √(2 / k)`. -/
theorem norm_charFun_outputLaw_sub_le {dIn dOut : ℕ} (S : MLPShape dIn dOut) (Cw : ℝ≥0)
    (hWidths : ∀ n ∈ S.hiddenWidths, 0 < n) (x : Fin dIn → ℝ)
    (t : EuclideanSpace ℝ (Fin dOut)) :
    ‖charFun ((S.deepLinearOutputLaw Cw x).map (WithLp.toLp 2)) t -
        Real.exp (-(Cw ^ (S.hiddenWidths.length + 1) * NeuralNetwork.normalizedEnergy x *
          (‖t‖ ^ 2 / 2)))‖ ≤
      Cw ^ (S.hiddenWidths.length + 1) * NeuralNetwork.normalizedEnergy x * (‖t‖ ^ 2 / 2) *
        (S.hiddenWidths.map fun n : ℕ => √(2 / n)).sum := by
  induction S with
  | output =>
    rw [firstLayerOutputLaw_eq_pi_gaussianReal, charFun_pi_gaussianReal]
    simp [MLPShape.hiddenWidths, MLPShape.widths]
  | @hidden dIn dOut k tail ih =>
    rw [hidden_hiddenWidths_cons] at hWidths ⊢
    have hk : 0 < k := hWidths k (by simp)
    have ih := fun y => ih (fun n hn => hWidths n (List.mem_cons_of_mem k hn)) y t
    have : IsProbabilityMeasure (oneLayerOutputLaw (ι := Fin dIn) (κ := Fin k) Cw x) := by
      rw [oneLayerOutputLaw_eq_pi_gaussianReal]
      infer_instance
    have hmean := integral_normalizedEnergy_pow_randomLayerKernel (κ := Fin k) Cw x 1 (by simpa)
    have hint := integrable_normalizedEnergy_pow_oneLayerOutputLaw (κ := Fin k) Cw x 1 (by simpa)
    simp only [pow_one, widthMomentFactor_one, mul_one] at hmean hint
    have h := norm_integral_sub_exp_neg_le
      (a := Cw ^ (tail.hiddenWidths.length + 1) * (‖t‖ ^ 2 / 2))
      (s := (tail.hiddenWidths.map fun n : ℕ => √(2 / n)).sum)
      (measurable_charFun_outputLaw tail Cw t).aestronglyMeasurable hint
      NeuralNetwork.normalizedEnergy_nonneg (by positivity) hmean fun y => by
        simpa only [mul_right_comm] using ih y
    rw [← charFun_map_deepLinearOutputLaw_hidden] at h
    have hb := h.trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (integral_abs_normalizedEnergy_sub_oneLayerOutputLaw_le Cw x hk) _) (by positivity))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    convert hb using 1
    · congr 4
      ring
    · ring

/-- **Weak Gaussian limit for wide deep linear networks.** Along any sequence of architectures of
fixed depth whose hidden widths all tend to infinity, in the sense that `∑ √(2 / n) → 0`, the law
of the output converges weakly to a product of centred Gaussian laws of variance
`Cw ^ (h + 1) * Q(x)`, with `h` the number of hidden layers. -/
theorem tendsto_outputLaw_of_tendsto_sum_sqrt {dIn dOut h : ℕ} (S : ℕ → MLPShape dIn dOut)
    (Cw : ℝ≥0) (x : Fin dIn → ℝ) (hDepth : ∀ᶠ w in atTop, (S w).hiddenWidths.length = h)
    (hWidths : ∀ᶠ w in atTop, ∀ n ∈ (S w).hiddenWidths, 0 < n)
    (hSum : Tendsto (fun w => ((S w).hiddenWidths.map fun n : ℕ => √(2 / n)).sum) atTop
      (nhds 0)) :
    Tendsto (fun w => (S w).deepLinearOutputProbabilityMeasure Cw x) atTop
      (nhds (iidGaussianProbabilityMeasure dOut
        (Cw ^ (h + 1) * NeuralNetwork.normalizedEnergyNNReal x))) := by
  refine ProbabilityMeasure.tendsto_pi_iff_tendsto_charFun.2 fun t => ?_
  have hlim : charFun ((iidGaussianProbabilityMeasure dOut
      (Cw ^ (h + 1) * NeuralNetwork.normalizedEnergyNNReal x) : Measure (Fin dOut → ℝ)).map
        (WithLp.toLp 2)) t =
      Real.exp (-(Cw ^ (h + 1) * NeuralNetwork.normalizedEnergy x * (‖t‖ ^ 2 / 2))) := by
    refine (charFun_pi_gaussianReal _ t).trans ?_
    simp
  rw [hlim, tendsto_iff_norm_sub_tendsto_zero]
  have hbound := hSum.const_mul
    (Cw ^ (h + 1) * NeuralNetwork.normalizedEnergy x * (‖t‖ ^ 2 / 2))
  rw [mul_zero] at hbound
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
  filter_upwards [hDepth, hWidths] with w hw hpos
  have hb := norm_charFun_outputLaw_sub_le (S w) Cw hpos x t
  rw [hw] at hb
  exact hb

/-- Fixed-depth deep-linear outputs converge weakly to the appropriate product Gaussian.

This is `tendsto_outputLaw_of_tendsto_sum_sqrt` for equal hidden widths, where the sum is
`hiddenDepth * √(2 / width)`.  Source: `docs/Renormalization.md`, Section
`sec:solution_DLN`, which asserts the Gaussian limit after the limit of the moments.
-/
theorem tendsto_outputLaw_fixedDepth_atTop (dIn dOut hiddenDepth : ℕ)
    (Cw : ℝ≥0) (x : Fin dIn → ℝ) :
    Tendsto
      (fun width : ℕ =>
        (MLPShape.constantHiddenShape dIn dOut width hiddenDepth).deepLinearOutputProbabilityMeasure
          Cw x)
      atTop
      (nhds (iidGaussianProbabilityMeasure dOut
        (Cw ^ (hiddenDepth + 1) * NeuralNetwork.normalizedEnergyNNReal x))) := by
  refine tendsto_outputLaw_of_tendsto_sum_sqrt _ Cw x
    (Eventually.of_forall fun w => by simp) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with w hw n hn
    rw [hiddenWidths_constantHiddenShape] at hn
    rwa [List.eq_of_mem_replicate hn]
  · have h := ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).sqrt).const_mul (hiddenDepth : ℝ)
    simpa [hiddenWidths_constantHiddenShape] using h

/-- At criticality and fixed finite width, every moment order at least four diverges with depth.

Informal proof: for `m≥2` and positive `width`, the factor `widthMomentFactor m width` contains
the strictly larger-than-one term `1+2/width`; all remaining terms are at least one.  Its powers
therefore tend to `+∞`, and multiplication by `q^m>0` preserves divergence.  Source:
`docs/Renormalization.md`, Section `sec:solution_DLN`,
`eq:deep-linear-higher-order-chaotic-limit`.
-/
theorem tendsto_correlatorAmplitude_fixedWidth_atTop (m width : ℕ) (q : ℝ)
    (hm : 2 ≤ m) (hwidth : 0 < width) (hq : 0 < q) :
    Tendsto (fun depth : ℕ => equalWidthCorrection m width depth * q ^ m)
      atTop atTop := by
  exact ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_widthMomentFactor hm hwidth)).comp
    (tendsto_sub_atTop_nat 1)).atTop_mul_const (pow_pos hq m)

/-- The fixed-depth large-width and fixed-width large-depth regimes do not commute.

This real-valued statement records the two relevant filter limits separately; it does not pretend
that `+∞` is a real number.

Informal proof: combine `tendsto_equalWidth_correlatorAmplitude` with
`tendsto_correlatorAmplitude_fixedWidth_atTop`.  The former has finite limit `q^m`; the latter
diverges to `+∞`.  Source: `docs/Renormalization.md`, discussion of noncommuting limits.
-/
theorem width_depth_limits_do_not_commute (m width depth : ℕ) (q : ℝ)
    (hm : 2 ≤ m) (hwidth : 0 < width) (hq : 0 < q) :
    Tendsto (fun n : ℕ => equalWidthCorrection m n depth * q ^ m)
        atTop (nhds (q ^ m)) ∧
      Tendsto (fun L : ℕ => equalWidthCorrection m width L * q ^ m)
        atTop atTop := by
  exact ⟨tendsto_equalWidth_correlatorAmplitude m depth q,
    tendsto_correlatorAmplitude_fixedWidth_atTop m width q hm hwidth hq⟩

/-- If `L n / n → r` then also `(L n - 1) / n → r`, with truncated subtraction. -/
private lemma tendsto_natSub_one_div {L : ℕ → ℕ} {r : ℝ}
    (hRatio : Tendsto (fun n : ℕ => (L n : ℝ) / (n : ℝ)) atTop (nhds r)) :
    Tendsto (fun n : ℕ => ((L n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds r) := by
  have hlow : Tendsto (fun n : ℕ => (L n : ℝ) / (n : ℝ) - 1 / (n : ℝ)) atTop (nhds r) := by
    simpa using hRatio.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hRatio (fun n => ?_) fun n => ?_
  · have h : (L n : ℝ) ≤ ((L n - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : L n ≤ L n - 1 + 1)
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (Nat.cast_nonneg n)

/-- The first-order coefficient of the width factor: `n (c_{2m}(n) - 1) → m (m - 1)`. -/
theorem tendsto_mul_widthMomentFactor_sub_one (m : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (widthMomentFactor m n - 1)) atTop
      (nhds ((m : ℝ) * (m - 1 : ℕ))) := by
  have hrem : Tendsto (fun n : ℕ => (n : ℝ) * (widthMomentFactor m n -
      (1 + ((m : ℝ) * (m - 1 : ℕ)) / (n : ℝ)))) atTop (nhds 0) := by
    have h := (Asymptotics.isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul
      (widthMomentFactor_sub_linear_isBigO m)
    refine h.trans_tendsto (tendsto_inv_atTop_nhds_zero_nat.congr' ?_)
    filter_upwards [eventually_ne_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    field_simp
  refine (zero_add ((m : ℝ) * (m - 1 : ℕ)) ▸ hrem.add_const _).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  field_simp
  ring

/-- Equal-width correction in the simultaneous width-depth scaling regime.

Proof: `n (c n - 1) → m (m - 1)` for the width factor `c n`, and `(L n - 1) / n → r`, so
`(L n - 1) (c n - 1) → m (m - 1) r`.  Then apply `Real.tendsto_one_add_pow_exp_of_tendsto_mul`.
The assumption `L n → ∞` of the source is not needed: for `r > 0` it follows, and for `r = 0` the
limit is one in any case.  Source: `docs/Renormalization.md`, double-scaling limit.
-/
theorem tendsto_equalWidthCorrection_doubleScaling (m : ℕ) (L : ℕ → ℕ) (r : ℝ)
    (hRatio : Tendsto (fun n : ℕ => (L n : ℝ) / (n : ℝ)) atTop (nhds r)) :
    Tendsto (fun n : ℕ => equalWidthCorrection m n (L n)) atTop
      (nhds (Real.exp ((m : ℝ) * (m - 1 : ℕ) * r))) := by
  have hg : Tendsto (fun n : ℕ => widthMomentFactor m n - 1) atTop (nhds 0) := by
    simpa using (tendsto_widthMomentFactor_atTop m).sub_const 1
  have hsg : Tendsto (fun n : ℕ => ((L n - 1 : ℕ) : ℝ) * (widthMomentFactor m n - 1)) atTop
      (nhds ((m : ℝ) * (m - 1 : ℕ) * r)) := by
    refine (mul_comm r _ ▸ (tendsto_natSub_one_div hRatio).mul
      (tendsto_mul_widthMomentFactor_sub_one m)).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    field_simp
  simpa [equalWidthCorrection_def] using Real.tendsto_one_add_pow_exp_of_tendsto_mul hg hsg

/-- Double-scaled fourth cumulant amplitude.

Informal proof: the fourth connected coefficient is `C₂-1`; specialize
`tendsto_equalWidthCorrection_doubleScaling` to `m=2` and use continuity of subtraction and
multiplication.  Source: `docs/Renormalization.md`, double-scaling four-point formula.
-/
theorem tendsto_fourthCumulantAmplitude_doubleScaling (L : ℕ → ℕ) (r q : ℝ)
    (hRatio : Tendsto (fun n : ℕ => (L n : ℝ) / (n : ℝ)) atTop (nhds r)) :
    Tendsto (fun n : ℕ => (equalWidthCorrection 2 n (L n) - 1) * q ^ 2) atTop
      (nhds ((Real.exp (2 * r) - 1) * q ^ 2)) := by
  have h := tendsto_equalWidthCorrection_doubleScaling 2 L r hRatio
  norm_num at h
  exact (h.sub_const 1).mul_const (q ^ 2)

/-- Double-scaled sixth cumulant amplitude.

Informal proof: the sixth connected coefficient is `C₃-3C₂+2`.  Apply the double-scaling theorem
at `m=3` and `m=2`, then use continuity of the finite linear combination and multiplication by
`q³`.  Source: `docs/Renormalization.md`, double-scaling six-point formula.
-/
theorem tendsto_sixthCumulantAmplitude_doubleScaling (L : ℕ → ℕ) (r q : ℝ)
    (hRatio : Tendsto (fun n : ℕ => (L n : ℝ) / (n : ℝ)) atTop (nhds r)) :
    Tendsto
      (fun n : ℕ =>
        (equalWidthCorrection 3 n (L n) - 3 * equalWidthCorrection 2 n (L n) + 2) * q ^ 3)
      atTop (nhds ((Real.exp (6 * r) - 3 * Real.exp (2 * r) + 2) * q ^ 3)) := by
  have h2 := tendsto_equalWidthCorrection_doubleScaling 2 L r hRatio
  have h3 := tendsto_equalWidthCorrection_doubleScaling 3 L r hRatio
  norm_num at h2 h3
  exact ((h3.sub (h2.const_mul 3)).add_const 2).mul_const (q ^ 3)

end NeuralNetwork.DeepLinear

end

end
