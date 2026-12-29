/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraint
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeightVariationalValue
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanAbsoluteDeviation
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.HalfspaceFactorReplacement
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentFactorReplacement
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignSumTail

/-!
# The free energy of the Ising perceptron for a weight with zeros

Let `w` be a measurable function with `1_[τ, ∞) ≤ w ≤ 1`, for example the indicator function of a
set that contains a half-line. The partition function is the uniform mean over `σ ∈ {-1, 1}^N` of
`∏ a, w (N^(-1/2) ∑ i, σ i x a i)`, and it may be zero. This file shows that its logarithm,
truncated at `-κ N` and divided by `N`, converges in mean to `max (-κ) 𝒫_w(α)`, for every density
`α ≥ 0` and every `κ < log 2`. Here `𝒫_w` is `perceptronWeightParisiValue w`.

The weight `w` is compared with `w ∨ exp (-n)`, whose logarithm is bounded. The comparison is
uniform in `N`. It uses that the configurations whose overlap with a given one is larger than a
level `c < 1` have the uniform mass at most `exp (-κ' N)`, where `κ < κ' < log 2` and `c` is close
to `1`.

## Main results

* `SpinGlasses.integral_log_max_weight_sub_le`: the comparison of two weights, for every `N`.
* `SpinGlasses.eventually_integral_abs_log_max_weight_sub_le`: the comparison with the variational
  value of a bounded activation, with an explicit rate.
* `SpinGlasses.tendsto_integral_abs_log_max_weight_sub`: the limit.

## References

* D. Fu, Y. Sohn, *Parisi formula for Ising and spherical perceptrons*, 2026,
  Theorem 1.7 and Proposition 8.6.
  The two truncation levels, `exp (-κ N)` for the partition function and a second one for the
  negative moments, are from Proposition 8.6.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Set
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {f v w : ℝ → ℝ} {N : ℕ} {α τ κ κ' c m : ℝ}

/-- The partition function for the weight `w` and the patterns `x`. -/
local macro "Z[" w:term ", " N:term ", " x:term "]" : term =>
  `(∫ σ, ∏ a, $w (patternField[$N, σ, $x a]) ∂uniformOn (univ : Set (Fin $N → ℤˣ)))

/-- The mass of the configurations with a large overlap is small. The level is less than `1`, and
the rate is any number less than `log 2`. -/
theorem exists_lt_one_forall_measureReal_lt_overlap_le (hκ0 : 0 ≤ κ) (hκ : κ < Real.log 2) :
    ∃ c ∈ Ico (0 : ℝ) 1, ∀ (N : ℕ) (σ : Fin N → ℤˣ),
      (uniformOn (univ : Set (Fin N → ℤˣ))).real {σ' | c < overlap[N, σ, σ']} ≤
        Real.exp (-(κ * N)) := by
  obtain ⟨c, hc, h⟩ := exists_lt_one_forall_measureReal_uniformOn_le_sum_units_mul_le hκ0 hκ
  refine ⟨c, hc, fun N σ => ?_⟩
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 := h (Fin N) (fun i => ((σ i : ℤ) : ℝ))
    fun i => by rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
  rw [Fintype.card_fin] at h1
  refine (measureReal_mono fun σ' hσ' => ?_).trans h1
  have h2 := (Set.mem_ofPred.1 hσ').le
  rw [dotProduct, le_inv_mul_iff₀ hN0] at h2
  simpa only [Set.mem_ofPred_eq, mul_comm] using h2

/-- The partition function lies in `[0, 1]` for a weight with values in `[0, 1]`. -/
theorem integral_prod_weight_mem_Icc (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {M : ℕ} (x : Fin M → Fin N → ℝ) :
    Z[w, N, x] ∈ Icc (0 : ℝ) 1 :=
  integral_mem_Icc_of_forall_mem_Icc (fun _ => Finset.prod_nonneg fun _ _ => hw0 _)
    fun _ => Finset.prod_le_one₀ (fun _ _ => hw0 _) fun _ _ => hw1 _

/-- The truncated logarithm of the partition function is integrable, for any law `Q` of the
patterns. -/
theorem integrable_log_max_weight {b : ℝ} (hb : b ≤ 0) (hw : Measurable w) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) {M : ℕ} (Q : Measure (Fin M → Fin N → ℝ)) [IsProbabilityMeasure Q] :
    Integrable (fun x => Real.log (max (Real.exp b) Z[w, N, x])) Q := by
  have h := measurable_integral_mul_prod_comp (ν := uniformOn (univ : Set (Fin N → ℤˣ)))
    (u := fun σ x => patternField[N, σ, x]) (W := fun _ => 1) (measurable_patternField_uncurry N)
    measurable_const hw M
  simp only [one_mul] at h
  exact .of_bound (measurable_const.max h).log.aestronglyMeasurable _
    (.of_forall fun x => abs_log_max_le (Real.exp_pos _) (Real.exp_le_one_iff.2 hb)
      (integral_prod_weight_mem_Icc hw0 hw1 x).2)

/-- The logarithm of the truncated fraction of the solutions is integrable, for any law `Q` of the
patterns. This is the case of an indicator function. -/
theorem integrable_log_max_ncard_patternField_mem {C : Set ℝ} {M : ℕ} {b : ℝ} (hb : b ≤ 0)
    (hC : MeasurableSet C) (Q : Measure (Fin M → Fin N → ℝ)) [IsProbabilityMeasure Q] :
    Integrable (fun x => Real.log (max (Real.exp b)
      (({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) / 2 ^ N))) Q := by
  simp only [ncard_patternField_mem_div_eq_integral]
  exact integrable_log_max_weight hb (measurable_one.indicator hC)
    (indicator_nonneg fun _ _ => zero_le_one) (indicator_le_self' fun _ _ => zero_le_one) Q

/-- **Comparison of two weights, uniformly in the size of the system.** Let
`1_[τ, ∞) ≤ v ≤ w ≤ 1`, and let the mass of the configurations that have an overlap larger than `c`
with a given one be at most `exp (-κ' N)`, where `κ' > κ ≥ 0`. The logarithms of the partition
functions, truncated at `-κ N`, differ in mean by at most `M` times a small power of
`𝔼 (w(G) - v(G))` plus an exponentially small term. -/
theorem integral_log_max_weight_sub_le (hN : N ≠ 0) (hv : Measurable v)
    (hvτ : (Ici τ).indicator 1 ≤ v) (hw : Measurable w) (hvw : v ≤ w) (hw1 : w ≤ 1) (hκ0 : 0 ≤ κ)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hm : (1 - c) ^ 2 = 3072 * m)
    (hcov : ∀ σ : Fin N → ℤˣ, (uniformOn (univ : Set (Fin N → ℤˣ))).real
      {σ' | c < overlap[N, σ, σ']} ≤ Real.exp (-(κ' * N))) (M : ℕ) :
    ∫ x, (Real.log (max (Real.exp (-(κ * N))) Z[w, N, x]) -
        Real.log (max (Real.exp (-(κ * N))) Z[v, N, x])) ∂patternLaw[M, N] ≤
      M * (m⁻¹ * √(2 * Real.exp (2 + τ ^ 2 / 2)) * (∫ y, (w y - v y) ∂gaussianReal 0 1) ^ m +
        κ * (2 * Real.exp (2 + τ ^ 2 / 2)) *
          (N * Real.exp (-((κ' - κ) * m / 6) * N))) := by
  have h0 (y : ℝ) : 0 ≤ v y := (indicator_nonneg (fun _ _ => zero_le_one) y).trans (hvτ y)
  have h := (isGaussianProcess_patternField N).integral_log_max_sub_log_max_prod_le_add
    (ν := uniformOn (univ : Set (Fin N → ℤˣ))) (W := fun _ => 1) (τ := τ)
    (measurable_patternField_uncurry N) (fun σ => integral_dotProduct_pi_gaussianReal _)
    (integral_patternField_sq hN) (Real.exp_pos (-(κ * N)))
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
    (Real.exp_pos (-((κ' - κ) / 12 * N))) hc0 hc1 hm (fun σ => ?_) hw hv h0 hvw hw1
    (fun y hy => le_antisymm ((hvw y).trans (hw1 y)) ?_) M measurable_const
    (fun _ => zero_le_one) (fun _ => le_rfl)
  · simp only [one_mul] at h
    refine h.trans_eq ?_
    rw [Real.log_exp, ← Real.exp_mul]
    ring_nf
  · simp only [integral_patternField_mul_patternField]
    refine (hcov σ).trans_eq ?_
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    push_cast
    ring_nf
  · simpa [indicator_of_mem (mem_Ici.2 hy)] using hvτ y

/-- The truncated logarithms of the two partition functions are ordered as the weights. -/
theorem log_max_weight_le_max_perceptronFreeEnergy (b : ℝ) (hv0 : 0 ≤ v)
    (hvf : ∀ y, v y ≤ Real.exp (f y)) {M : ℕ} (x : Fin M → Fin N → ℝ) :
    Real.log (max (Real.exp b) Z[v, N, x]) ≤ max b (perceptronFreeEnergy f x) := by
  rw [← log_max_exp_perceptronFreeEnergy, exp_perceptronFreeEnergy_eq_integral]
  exact Real.log_le_log (lt_max_of_lt_left (Real.exp_pos _)) (max_le_max le_rfl
    (integral_mono .of_finite .of_finite fun σ => Finset.prod_le_prod₀ (fun _ _ => hv0 _)
      fun _ _ => hvf _))

/-- **The free energy of a weight against a number `ℓ`, for any law `Q` of the patterns.** Let
`0 ≤ v ≤ exp f ≤ 1`. The mean distance to `ℓ` for the weight `v` is at most the one for the
activation `f`, plus the mean difference of the two truncated logarithms, divided by `N`. -/
theorem integral_abs_log_max_weight_sub_le {M : ℕ} (Q : Measure (Fin M → Fin N → ℝ))
    [IsProbabilityMeasure Q] (hκ0 : 0 ≤ κ) (hv : Measurable v) (hv0 : 0 ≤ v) (hf : Measurable f)
    (hvf : ∀ y, v y ≤ Real.exp (f y)) (hf0 : ∀ y, f y ≤ 0) (ℓ : ℝ) :
    ∫ x, |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(κ * N))) Z[v, N, x]) - ℓ| ∂Q ≤
      (N : ℝ)⁻¹ * ∫ x, (Real.log (max (Real.exp (-(κ * N))) Z[fun y => Real.exp (f y), N, x]) -
          Real.log (max (Real.exp (-(κ * N))) Z[v, N, x])) ∂Q +
        ∫ x, |(N : ℝ)⁻¹ * max (-(κ * N)) (perceptronFreeEnergy f x) - ℓ| ∂Q := by
  have hb : -(κ * N) ≤ 0 := neg_nonpos.2 (by positivity)
  have hFi := (integrable_max_perceptronFreeEnergy hb hf hf0 Q).const_mul (N : ℝ)⁻¹
  have hSi := (integrable_log_max_weight hb hv hv0
    (fun y => (hvf y).trans (Real.exp_le_one_iff.2 (hf0 y))) Q).const_mul (N : ℝ)⁻¹
  have hAi := (hFi.sub (integrable_const ℓ)).abs
  simp only [← exp_perceptronFreeEnergy_eq_integral, log_max_exp_perceptronFreeEnergy]
  rw [← integral_const_mul]
  simp only [mul_sub]
  refine (integral_mono (hSi.sub (integrable_const _)).abs ((hFi.sub hSi).add hAi)
    fun x => ?_).trans_eq (integral_add (hFi.sub hSi) hAi)
  have h5 := mul_le_mul_of_nonneg_left
    (log_max_weight_le_max_perceptronFreeEnergy (-(κ * N)) hv0 hvf x)
      (by positivity : 0 ≤ (N : ℝ)⁻¹)
  refine (abs_sub_le _ ((N : ℝ)⁻¹ * max (-(κ * N)) (perceptronFreeEnergy f x)) _).trans
    (add_le_add_left ?_ _)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h5)]
  exact le_rfl

/-- **The free energy of a weight against the variational value of an activation.** Let
`1_[τ, ∞) ≤ v ≤ exp f ≤ 1`, and let the overlap condition hold for all `N`. If `M N / N → α`, then
for all large `N` the logarithm of the partition function for `v`, truncated at `-κ N` and divided
by `N`, is close in mean to `max (-κ) 𝒫_f(α)`. The bound is a small power of
`𝔼 (exp f(G) - v(G))`. -/
theorem eventually_integral_abs_log_max_weight_sub_le {M : ℕ → ℕ} (hv : Measurable v)
    (hvτ : (Ici τ).indicator 1 ≤ v) (hf : Measurable f) (hfO : f =O[⊤] fun x => 1 + |x|)
    (hvf : ∀ y, v y ≤ Real.exp (f y)) (hf0 : ∀ y, f y ≤ 0) (hκ0 : 0 ≤ κ) (hκ : κ < κ')
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hm : (1 - c) ^ 2 = 3072 * m)
    (hcov : ∀ N : ℕ, N ≠ 0 → ∀ σ : Fin N → ℤˣ, (uniformOn (univ : Set (Fin N → ℤˣ))).real
      {σ' | c < overlap[N, σ, σ']} ≤ Real.exp (-(κ' * N)))
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∫ x, |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(κ * N))) Z[v, N, x]) -
        max (-κ) (perceptronParisiValue f α)| ∂patternLaw[M N, N] ≤
      α * (m⁻¹ * √(2 * Real.exp (2 + τ ^ 2 / 2)) *
        (∫ y, (Real.exp (f y) - v y) ∂gaussianReal 0 1) ^ m) + δ := by
  have hv0 (y : ℝ) : 0 ≤ v y := (indicator_nonneg (fun _ _ => zero_le_one) y).trans (hvτ y)
  have hf1 : (fun y => Real.exp (f y)) ≤ 1 := fun y => Real.exp_le_one_iff.2 (hf0 y)
  have hm0 : 0 < m := by nlinarith [pow_pos (sub_pos.2 hc1) 2]
  set K := m⁻¹ * √(2 * Real.exp (2 + τ ^ 2 / 2)) *
    (∫ y, (Real.exp (f y) - v y) ∂gaussianReal 0 1) ^ m
  have h1 := tendsto_integral_abs_max_perceptronFreeEnergy_sub (b := fun N => -(κ * N)) (κ := -κ)
    (fun N hN => by field_simp) hf hfO hM
  have hexp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 ((κ' - κ) * m / 6)
    (by have := mul_pos (sub_pos.2 hκ) hm0; positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [Function.comp_def, Real.rpow_one] at hexp
  have h2 := (hM.mul ((hexp.const_mul (κ * (2 * Real.exp (2 + τ ^ 2 / 2)))).const_add K)).add h1
  rw [mul_zero, add_zero, add_zero] at h2
  filter_upwards [h2.eventually_le_const (lt_add_of_pos_right (α * K) hδ), eventually_ne_atTop 0]
    with N hN hN0
  refine le_trans ?_ hN
  refine ((integral_abs_log_max_weight_sub_le patternLaw[M N, N] hκ0 hv hv0 hf hvf hf0 _).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (integral_log_max_weight_sub_le hN0 hv hvτ hf.exp
      hvf hf1 hκ0 hc0 hc1 hm (hcov N hN0) (M N)) (by positivity : 0 ≤ (N : ℝ)⁻¹)) _)).trans_eq
        (by ring)

/-! ### The limit -/

/-- The bounded activations `log (v ∨ exp (-n))` for a weight `0 ≤ v ≤ 1`. -/
theorem log_max_exp_neg_properties (hv : Measurable v) (hv1 : v ≤ 1) (n : ℕ) :
    Measurable (fun y => Real.log (max (v y) (Real.exp (-n)))) ∧
      (∀ y, |Real.log (max (v y) (Real.exp (-n)))| ≤ n) ∧
      (∀ y, Real.log (max (v y) (Real.exp (-n))) ≤ 0) ∧
      ∀ y, Real.exp (Real.log (max (v y) (Real.exp (-n)))) = max (v y) (Real.exp (-n)) := by
  have hp (y : ℝ) : 0 < max (v y) (Real.exp (-n)) := lt_max_of_lt_right (Real.exp_pos _)
  have h1 (y : ℝ) : Real.log (max (v y) (Real.exp (-n))) ≤ 0 :=
    Real.log_nonpos (hp y).le (max_le (hv1 y) (Real.exp_le_one_iff.2 (by simp)))
  refine ⟨(hv.max measurable_const).log, fun y => ?_, h1, fun y => Real.exp_log (hp y)⟩
  rw [abs_of_nonpos (h1 y), neg_le, Real.le_log_iff_exp_le (hp y)]
  exact le_max_right _ _

/-- The weights `v ∨ exp (-n)` converge to `v ≥ 0`. -/
private theorem tendsto_max_exp_neg {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => max a (Real.exp (-n))) atTop (𝓝 a) := by
  simpa [ha] using (tendsto_const_nhds (x := a)).max
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

/-- **The variational value of a weight is the limit of the variational values of the activations
`log (w ∨ exp (-n))`,** in `[-∞, ∞]`. -/
theorem tendsto_perceptronParisiValue_log_max (hv : Measurable v)
    (hvτ : (Ici τ).indicator 1 ≤ v) (hv1 : v ≤ 1) (hα : 0 ≤ α) :
    Tendsto (fun n : ℕ => (perceptronParisiValue (fun y => Real.log (max (v y) (Real.exp (-n)))) α :
      EReal)) atTop (𝓝 (perceptronWeightParisiValue v α)) := by
  have hv0 (y : ℝ) : 0 ≤ v y := (indicator_nonneg (fun _ _ => zero_le_one) y).trans (hvτ y)
  have hF := log_max_exp_neg_properties hv hv1
  refine (tendsto_perceptronWeightParisiValue (w := fun (n : ℕ) y => max (v y) (Real.exp (-n)))
    (fun n => hv.max measurable_const) (fun n y => le_max_left _ _)
    (fun n y => max_le (hv1 y) (Real.exp_le_one_iff.2 (by simp))) hv hvτ hv1
    (fun y => tendsto_max_exp_neg (hv0 y)) hα).congr fun n => ?_
  rw [← perceptronWeightParisiValue_exp (hF n).1 (isBigO_one_add_abs_of_forall_abs_le (hF n).2.1)
    hα]
  simp only [(hF n).2.2.2]

/-- The truncated variational value is a real number, and it is the limit of the truncated values
for the activations `log (w ∨ exp (-n))`. -/
private theorem tendsto_max_perceptronParisiValue_log_max (κ : ℝ) (hv : Measurable v)
    (hvτ : (Ici τ).indicator 1 ≤ v) (hv1 : v ≤ 1) (hα : 0 ≤ α) :
    Tendsto (fun n : ℕ => max (-κ)
      (perceptronParisiValue (fun y => Real.log (max (v y) (Real.exp (-n)))) α)) atTop
        (𝓝 (max ((-κ : ℝ) : EReal) (perceptronWeightParisiValue v α)).toReal) := by
  have hv0 : 0 ≤ v := fun y => (indicator_nonneg (fun _ _ => zero_le_one) y).trans (hvτ y)
  have h := (tendsto_const_nhds (x := ((-κ : ℝ) : EReal))).max
    (tendsto_perceptronParisiValue_log_max hv hvτ hv1 hα)
  refine ((EReal.tendsto_toReal ?_ ?_).comp h).congr fun n => ?_
  · exact (max_lt (EReal.coe_lt_top _)
      ((perceptronWeightParisiValue_nonpos hv0 hv1 hα).trans_lt EReal.zero_lt_top)).ne
  · exact ((EReal.bot_lt_coe _).trans_le (le_max_left _ _)).ne'
  · simp only [Function.comp_apply, ← EReal.coe_strictMono.monotone.map_max, EReal.toReal_coe]

/-- **The limit for a weight with zeros, from the bounded activations.** Let `1_[τ, ∞) ≤ v ≤ 1`, and
let the patterns have any laws `Q N`. Suppose that for every `a > 0` and all large `n` the truncated
free energy for `v` is, for all large `N`, `a`-close in mean to the truncated Gaussian variational
value of the activation `log (v ∨ exp (-n))`. Then it converges in mean to `max (-κ) 𝒫_v(α)`. -/
theorem tendsto_integral_abs_log_max_weight_sub_of_eventually {M : ℕ → ℕ}
    {Q : ∀ N, Measure (Fin (M N) → Fin N → ℝ)} [∀ N, IsProbabilityMeasure (Q N)]
    (hv : Measurable v) (hvτ : (Ici τ).indicator 1 ≤ v) (hv1 : v ≤ 1) (hκ0 : 0 ≤ κ) (hα : 0 ≤ α)
    (h : ∀ a > 0, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∫ x, |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(κ * N))) Z[v, N, x]) - max (-κ)
        (perceptronParisiValue (fun y => Real.log (max (v y) (Real.exp (-n)))) α)| ∂Q N ≤ a) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(κ * N))) Z[v, N, x]) -
        (max ((-κ : ℝ) : EReal) (perceptronWeightParisiValue v α)).toReal| ∂Q N) atTop (𝓝 0) := by
  have hv0 : 0 ≤ v := fun y => (indicator_nonneg (fun _ _ => zero_le_one) y).trans (hvτ y)
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun N =>
    ha.trans_le (integral_nonneg fun x => abs_nonneg _), fun a ha => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := ((h _ (half_pos ha)).and (Metric.tendsto_nhds.1
    (tendsto_max_perceptronParisiValue_log_max κ hv hvτ hv1 hα) _ (half_pos ha))).exists
  filter_upwards [hn1] with N hN
  rw [Real.dist_eq] at hn2
  exact (integral_norm_sub_le_add_norm_sub (((integrable_log_max_weight
    (neg_nonpos.2 (by positivity)) hv hv0 hv1 (Q N)).const_mul (N : ℝ)⁻¹).sub
      (integrable_const _)) _).trans_lt
      ((add_lt_add_of_le_of_lt hN hn2).trans_eq (add_halves a))

/-- **The free energy for a weight with zeros, under an overlap condition.** Let
`1_[τ, ∞) ≤ v ≤ 1`, and let the mass of the configurations with an overlap larger than `c < 1` be at
most `exp (-κ' N)`, where `κ' > κ ≥ 0`. If `M N / N → α`, then the logarithm of the partition
function, truncated at `-κ N` and divided by `N`, converges in mean to `max (-κ) 𝒫_v(α)`. -/
theorem tendsto_integral_abs_log_max_weight_sub_of_overlap {M : ℕ → ℕ} (hv : Measurable v)
    (hvτ : (Ici τ).indicator 1 ≤ v) (hv1 : v ≤ 1) (hκ0 : 0 ≤ κ) (hκ : κ < κ')
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hcov : ∀ N : ℕ, N ≠ 0 → ∀ σ : Fin N → ℤˣ, (uniformOn (univ : Set (Fin N → ℤˣ))).real
      {σ' | c < overlap[N, σ, σ']} ≤ Real.exp (-(κ' * N)))
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(κ * N))) Z[v, N, x]) -
        (max ((-κ : ℝ) : EReal) (perceptronWeightParisiValue v α)).toReal| ∂patternLaw[M N, N])
      atTop (𝓝 0) := by
  have hα := nonneg_of_tendsto_natCast_div hM
  have hv0 : 0 ≤ v := fun y => (indicator_nonneg (fun _ _ => zero_le_one) y).trans (hvτ y)
  have hF := log_max_exp_neg_properties hv hv1
  obtain ⟨m, hm⟩ : ∃ m, (1 - c) ^ 2 = 3072 * m := ⟨(1 - c) ^ 2 / 3072, by ring⟩
  have hm0 : 0 < m := by nlinarith [pow_pos (sub_pos.2 hc1) 2]
  have hε : Tendsto (fun n : ℕ => ∫ y, (Real.exp (Real.log (max (v y) (Real.exp (-n)))) - v y)
      ∂gaussianReal 0 1) atTop (𝓝 0) := by
    simp only [(hF _).2.2.2]
    refine squeeze_zero (fun n => integral_nonneg fun y => sub_nonneg.2 (le_max_left _ _))
      (fun n => ?_) (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine (integral_mono_of_nonneg (.of_forall fun y => sub_nonneg.2 (le_max_left _ _))
      (integrable_const (Real.exp (-n))) (.of_forall fun y => ?_)).trans_eq (by simp)
    rw [sub_le_iff_le_add]
    exact max_le (le_add_of_nonneg_left (Real.exp_pos _).le) (le_add_of_nonneg_right (hv0 y))
  have hK := ((hε.rpow_const (p := m) (.inr hm0.le)).const_mul
    (m⁻¹ * √(2 * Real.exp (2 + τ ^ 2 / 2)))).const_mul α
  rw [Real.zero_rpow hm0.ne', mul_zero, mul_zero] at hK
  refine tendsto_integral_abs_log_max_weight_sub_of_eventually hv hvτ hv1 hκ0 hα fun a ha => ?_
  filter_upwards [hK.eventually_le_const (half_pos ha)] with n hn
  filter_upwards [eventually_integral_abs_log_max_weight_sub_le hv hvτ (hF n).1
    (isBigO_one_add_abs_of_forall_abs_le (hF n).2.1)
    (fun y => (le_max_left _ _).trans_eq ((hF n).2.2.2 y).symm) (hF n).2.2.1 hκ0 hκ hc0 hc1 hm hcov
    hM (half_pos ha)] with N hN
  exact hN.trans ((add_le_add_left hn _).trans_eq (add_halves a))

/-- **The free energy of the Ising perceptron for a weight with zeros, at every density.** Let
`1_[τ, ∞) ≤ v ≤ 1` be measurable, `α ≥ 0` and `0 ≤ κ < log 2`. If `M N / N → α`, then the logarithm
of the partition function, truncated at `-κ N` and divided by `N`, converges in mean to
`max (-κ) 𝒫_v(α)`. -/
theorem tendsto_integral_abs_log_max_weight_sub {M : ℕ → ℕ} (hv : Measurable v)
    (hvτ : (Ici τ).indicator 1 ≤ v) (hv1 : v ≤ 1) (hκ0 : 0 ≤ κ) (hκ : κ < Real.log 2)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(κ * N))) Z[v, N, x]) -
        (max ((-κ : ℝ) : EReal) (perceptronWeightParisiValue v α)).toReal| ∂patternLaw[M N, N])
      atTop (𝓝 0) := by
  obtain ⟨κ', h1, h2⟩ := exists_between hκ
  obtain ⟨c, hc, h⟩ := exists_lt_one_forall_measureReal_lt_overlap_le (hκ0.trans h1.le) h2
  exact tendsto_integral_abs_log_max_weight_sub_of_overlap hv hvτ hv1 hκ0 h1 hc.1 hc.2
    (fun N _ => h N) hM

end SpinGlasses
