/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Fluctuations
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Asymptotics
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.ScaleMixture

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

/-- The width correction tends to one as the width grows. -/
lemma tendsto_widthMomentFactor_atTop (m : ℕ) :
    Tendsto (fun width : ℕ => widthMomentFactor m width) atTop (nhds 1) := by
  simp only [widthMomentFactor_def]
  have h : ∀ s ∈ Finset.range m,
      Tendsto (fun width : ℕ => 1 + (2 * s : ℝ) / (width : ℝ)) atTop (nhds 1) := fun s _ => by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 * s : ℝ)).const_add 1
  simpa using tendsto_finsetProd _ h

/-- At fixed depth, every equal-width correlator amplitude approaches its Gaussian value.

Informal proof: each factor in `widthMomentFactor m n` tends to one, hence its fixed power tends to
one.  Multiply by the fixed two-point amplitude.  This is also an immediate consequence of
`widthMomentFactor_sub_linear_isBigO`.  Source: `docs/Renormalization.md`, Section
`sec:infinite-width-limit_DLN`.
-/
theorem tendsto_equalWidth_correlatorAmplitude (m depth : ℕ) (G2 : ℝ) :
    Tendsto (fun width : ℕ => equalWidthCorrection m width depth * G2 ^ m)
      atTop (nhds (G2 ^ m)) := by
  simpa [equalWidthCorrection] using
    ((tendsto_widthMomentFactor_atTop m).pow (depth - 1)).mul_const (G2 ^ m)

/-- Fixed-depth deep-linear outputs converge weakly to the appropriate product Gaussian.

This is the equal-width case of
`tendsto_deepLinearOutputProbabilityMeasure_of_tendsto_sum_inv_hiddenWidths`.  Source:
`docs/Renormalization.md`, Section `sec:infinite-width-limit_DLN`.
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
  have hw : ∀ width h m : ℕ,
      (MLPShape.constantHiddenShape m dOut width h).hiddenWidths =
        List.replicate h width := fun width h => by
    induction h with
    | zero => simp [MLPShape.constantHiddenShape, MLPShape.hiddenWidths, MLPShape.widths]
    | succ h ih =>
      intro m
      rw [MLPShape.constantHiddenShape, hiddenWidths_hidden, ih width, List.replicate_succ]
  refine tendsto_deepLinearOutputProbabilityMeasure_of_tendsto_sum_inv_hiddenWidths _ _ _ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with width hwidth n hn
    rw [hw] at hn
    exact List.eq_of_mem_replicate hn ▸ hwidth
  · simpa [hw, List.sum_replicate, div_eq_mul_inv] using
      (tendsto_const_div_atTop_nhds_zero_nat (hiddenDepth : ℝ))
  · simp only [hw, List.length_replicate]
    exact tendsto_const_nhds

/-- At criticality and fixed finite width, every moment order at least four diverges with depth.

Informal proof: for `m≥2` and positive `width`, the factor `widthMomentFactor m width` contains
the strictly larger-than-one term `1+2/width`; all remaining terms are at least one.  Its powers
therefore tend to `+∞`, and multiplication by `q^m>0` preserves divergence.  Source:
`docs/Renormalization.md`, Section `sec:large-depth-behavior_DLN`.
-/
theorem tendsto_correlatorAmplitude_fixedWidth_atTop (m width : ℕ) (q : ℝ)
    (hm : 2 ≤ m) (hwidth : 0 < width) (hq : 0 < q) :
    Tendsto (fun depth : ℕ => equalWidthCorrection m width depth * q ^ m)
      atTop atTop := by
  have hfac : 1 < widthMomentFactor m width := by
    have h1 : ∀ s ∈ Finset.range m, (1 : ℝ) ≤ 1 + (2 * s : ℝ) / (width : ℝ) := fun s _ =>
      le_add_of_nonneg_right (by positivity)
    have h2 : 1 + (2 * (1 : ℕ) : ℝ) / width ≤
        ∏ s ∈ Finset.range m, (1 + (2 * s : ℝ) / (width : ℝ)) := by
      have h1m : 1 ∈ Finset.range m := Finset.mem_range.2 (by omega)
      rw [← Finset.mul_prod_erase _ _ h1m]
      exact le_mul_of_one_le_right (zero_le_one.trans (h1 1 h1m))
        (Finset.one_le_prod₀ fun s hs => h1 s (Finset.mem_of_mem_erase hs))
    rw [widthMomentFactor_def]
    refine lt_of_lt_of_le ?_ h2
    have : (0 : ℝ) < width := by exact_mod_cast hwidth
    simp only [Nat.cast_one, mul_one, lt_add_iff_pos_right]
    positivity
  exact ((tendsto_pow_atTop_atTop_of_one_lt hfac).comp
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

/-- Equal-width correction in the simultaneous width-depth scaling regime.

Informal proof: write the factor as `1 + m(m-1)/n + O(n⁻²)`.  Under `L(n)/n→r` and
`L(n)→∞`, the linear exponent tends to `m(m-1)r`, while `L(n)` times the quadratic error tends to
zero.  Apply the logarithmic `(1+u_n)^(L n)` exponential limit; the subtraction of one from depth
is negligible.  Source: <https://en.wikipedia.org/wiki/Exponential_function#Formal_definition>.
-/
theorem tendsto_equalWidthCorrection_doubleScaling (m : ℕ) (L : ℕ → ℕ) (r : ℝ)
    (hL : Tendsto L atTop atTop)
    (hRatio : Tendsto (fun n : ℕ => (L n : ℝ) / (n : ℝ)) atTop (nhds r)) :
    Tendsto (fun n : ℕ => equalWidthCorrection m n (L n)) atTop
      (nhds (Real.exp ((m : ℝ) * (m - 1 : ℕ) * r))) := by
  have hsum : (∑ s ∈ Finset.range m, (2 * s : ℝ) * r) = (m : ℝ) * (m - 1 : ℕ) * r := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Nat.cast_sum, mul_comm (2 : ℝ)]
    exact_mod_cast congrArg (fun k : ℕ => (k : ℝ) * r) (Finset.sum_range_id_mul_two m)
  have hL1 : Tendsto (fun n : ℕ => ((L n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds r) := by
    have h := hRatio.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    rw [Nat.cast_sub hn, Nat.cast_one, sub_div]
  have hfac : ∀ s ∈ Finset.range m, Tendsto
      (fun n : ℕ => (1 + (2 * s : ℝ) / (n : ℝ)) ^ (L n - 1)) atTop
      (nhds (Real.exp ((2 * s : ℝ) * r))) := fun s _ => by
    have hlog := (Real.tendsto_mul_log_one_add_div_atTop (2 * s : ℝ)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine ((hL1.mul hlog).rexp.congr' ?_).trans (by rw [mul_comm])
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < 1 + (2 * s : ℝ) / n := by positivity
    rw [Function.comp_apply, ← mul_assoc, div_mul_cancel₀ _ hn'.ne', Real.exp_natCast_mul,
      Real.exp_log hpos]
  simp only [equalWidthCorrection, widthMomentFactor_def, ← Finset.prod_pow]
  rw [← hsum, Real.exp_sum]
  exact tendsto_finsetProd _ hfac

/-- Double-scaled fourth cumulant amplitude.

Informal proof: the fourth connected coefficient is `C₂-1`; specialize
`tendsto_equalWidthCorrection_doubleScaling` to `m=2` and use continuity of subtraction and
multiplication.  Source: `docs/Renormalization.md`, double-scaling four-point formula.
-/
theorem tendsto_fourthCumulantAmplitude_doubleScaling (L : ℕ → ℕ) (r q : ℝ)
    (hL : Tendsto L atTop atTop)
    (hRatio : Tendsto (fun n : ℕ => (L n : ℝ) / (n : ℝ)) atTop (nhds r)) :
    Tendsto (fun n : ℕ => (equalWidthCorrection 2 n (L n) - 1) * q ^ 2) atTop
      (nhds ((Real.exp (2 * r) - 1) * q ^ 2)) := by
  have h := tendsto_equalWidthCorrection_doubleScaling 2 L r hL hRatio
  norm_num at h
  exact (h.sub_const 1).mul_const (q ^ 2)

/-- Double-scaled sixth cumulant amplitude.

Informal proof: the sixth connected coefficient is `C₃-3C₂+2`.  Apply the double-scaling theorem
at `m=3` and `m=2`, then use continuity of the finite linear combination and multiplication by
`q³`.  Source: `docs/Renormalization.md`, double-scaling six-point formula.
-/
theorem tendsto_sixthCumulantAmplitude_doubleScaling (L : ℕ → ℕ) (r q : ℝ)
    (hL : Tendsto L atTop atTop)
    (hRatio : Tendsto (fun n : ℕ => (L n : ℝ) / (n : ℝ)) atTop (nhds r)) :
    Tendsto
      (fun n : ℕ =>
        (equalWidthCorrection 3 n (L n) - 3 * equalWidthCorrection 2 n (L n) + 2) * q ^ 3)
      atTop (nhds ((Real.exp (6 * r) - 3 * Real.exp (2 * r) + 2) * q ^ 3)) := by
  have h2 := tendsto_equalWidthCorrection_doubleScaling 2 L r hL hRatio
  have h3 := tendsto_equalWidthCorrection_doubleScaling 3 L r hL hRatio
  norm_num at h2 h3
  exact ((h3.sub (h2.const_mul 3)).add_const 2).mul_const (q ^ 3)

end NeuralNetwork.DeepLinear

end

end
