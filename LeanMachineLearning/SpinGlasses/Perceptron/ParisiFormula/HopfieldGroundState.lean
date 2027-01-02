/-
Copyright (c) 2027 Alex Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Nguyen
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MemLpDotProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
import Mathlib.Analysis.Real.Pi.Bounds
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.RandomWeightedSum
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherGaussian
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import TauCeti.Probability.Distributions.Gaussian.Moments
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ZeroTemperatureFreeEnergy
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SplitIndependentEnergyTerms
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.GaussianHopfieldGroundState
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.GaussianHopfieldOneStepBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldExponentialMomentLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldFreeEnergyConcentration
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawUniversality
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticFreeEnergyLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticTruncation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticUniformField

/-!
# The largest energy of the Hopfield model with random signs

Let `x a`, `a < M N`, be patterns in `ℝ^N` with independent entries, and let `M N / N → α > 0`. The
energy of the Hopfield model is `∑ₐ (N^{-1/2} σ · xₐ)² / 2` for `σ ∈ {±1}^N`. The free energy per
spin at every inverse temperature `b` has a limit `P b` if the entries have mean `0`, variance `1`
and bounded exponential moments of every order, and one pattern has the entries `±1`
(`HopfieldExponentialMomentLimit.lean`). So the largest energy per spin has a limit `E`, which is
the limit of `P b / b`. It is at least `(1 + α) / 2`, the energy of a stored pattern.

Let `E_G` be the limit for Gaussian patterns. If `E_G < (1 + α) / 2`, then the largest energy for
random signs is larger, and so is the limit of the free energy for large `b`. The loads `α` with
this property form an interval that starts at `0`. It contains all `α < 0.055`, by the bound for
`E_G` in `GaussianHopfieldOneStepBound.lean`.

## Main results

* `SpinGlasses.exists_tendsto_integral_abs_max_half_mul_sq_of_integral_exp_le`: the limit of the
  largest energy.
* `SpinGlasses.sq_add_half_le_of_tendsto_integral_abs_max`: the limit is at least `(m² + α) / 2` if
  `𝔼 |x| ≥ m` for the entries of one pattern.
* `SpinGlasses.integral_max_sum_half_sq_patternField_rademacher_le`,
  `SpinGlasses.integral_perceptronFreeEnergy_rademacher_le`: random signs are dominated by Gaussian
  patterns with the factor `π / 2`, for every number of patterns and spins.
* `SpinGlasses.half_pi_le_of_forall_integral_max_rademacher_le`: the factor `π / 2` is optimal.
* `SpinGlasses.exists_tendsto_integral_abs_max_half_mul_sq_mem_Icc`: lower and upper bounds for the
  limits for random signs and Gaussian patterns, which meet for `α → 0`.
* `SpinGlasses.sub_half_le_sub_half_of_tendsto_integral_abs_max`: the limit of the largest energy
  minus `α / 2` increases with the load `α`.
* `SpinGlasses.exists_tendsto_integral_abs_max_half_mul_sq_rademacher_gaussian_lt`: random signs
  have a larger energy than Gaussian patterns.
* `SpinGlasses.exists_tendsto_integral_abs_perceptronFreeEnergy_rademacher_gaussian_lt`: random
  signs have a larger free energy than Gaussian patterns at low temperature, if
  `E_G < (1 + α) / 2`.
* `SpinGlasses.exists_tendsto_integral_abs_max_half_mul_sq_mul_add_log_two_lt`: explicit loads and
  temperatures.

## References

* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306, Proposition 1.6: the region `α < (π - 2)² / (8π)` and its
  threshold of `b`. No source was found for the larger region.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Real Finset TauCeti.Probability

namespace SpinGlasses

open scoped IsingPerturbation

variable {α : ℝ}

/-- **The region of the load:** `(√α + √(2/π))² < 1 + α` if `α < (π - 2)² / (8π)`. -/
theorem sq_sqrt_add_sqrt_two_div_pi_lt (hα : 0 ≤ α) (h : α < (π - 2) ^ 2 / (8 * π)) :
    (√α + √(2 / π)) ^ 2 < 1 + α := by
  have hπ : 2 < π := by linarith [pi_gt_three]
  have hm2 := sq_sqrt (show 0 ≤ 2 / π by positivity)
  have hs2 := sq_sqrt hα
  have hm : 0 < √(2 / π) := by positivity
  have hs : √α < (π - 2) / (2 * π * √(2 / π)) := by
    refine lt_of_pow_lt_pow_left₀ 2 (div_nonneg (by linarith) (by positivity)) ?_
    rw [hs2, div_pow, mul_pow, hm2]
    exact h.trans_eq (by field_simp; ring)
  rw [lt_div_iff₀ (by positivity)] at hs
  have key : 2 * √α * √(2 / π) < 1 - 2 / π := by
    rw [show 1 - 2 / π = (π - 2) / π by field_simp, lt_div_iff₀ pi_pos]
    linarith
  nlinarith

/-- The second moment of a linear combination of independent centred coordinates of variance `1`. -/
private lemma integral_sq_sum_mul_pi {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (h0 : ∀ i, ∫ y, y ∂μ i = 0)
    (h1 : ∀ i, ∫ y, y ^ 2 ∂μ i = 1) (c : ι → ℝ) :
    ∫ x, (∑ i, c i * x i) ^ 2 ∂Measure.pi μ = ∑ i, c i ^ 2 := by
  have hL (i) : MemLp id 2 (μ i) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
      (.of_integral_ne_zero (by simp [h1 i]))
  have hmean (i) : ∫ x, x i ∂Measure.pi μ = 0 :=
    (integral_comp_eval (μ := μ) (i := i) (f := fun y => y)
      (hL i).aestronglyMeasurable).trans (h0 i)
  have hvar (i) : Var[fun x : ι → ℝ => x i; Measure.pi μ] = 1 := by
    rw [variance_of_integral_eq_zero (measurable_pi_apply i).aemeasurable (hmean i)]
    exact (integral_comp_eval (μ := μ) (i := i) (f := fun y => y ^ 2)
      ((hL i).aestronglyMeasurable.pow 2)).trans (h1 i)
  rw [integral_sq_sum_mul_eq (P := Measure.pi μ) (ε := fun i x => x i)
    (fun _ _ h => (iIndepFun_pi (μ := μ) (X := fun _ y => y) fun _ => aemeasurable_id).indepFun h)
    fun i => (hL i).comp_measurePreserving (measurePreserving_eval μ i)]
  simp [hmean, hvar]

variable {M N : ℕ}

/-- The energy `∑ a, (N^{-1/2} σ · x a)² / 2` of a configuration is integrable, if the entries of
the patterns are independent with finite second moments. -/
private lemma integrable_sum_half_sq_patternField {μ : Fin M → Fin N → Measure ℝ}
    [∀ a i, IsProbabilityMeasure (μ a i)] (h1 : ∀ a i, ∫ y, y ^ 2 ∂μ a i = 1)
    (σ : Fin N → ℤˣ) :
    Integrable (fun x => ∑ a, patternField[N, σ, x a] ^ 2 / 2)
      (Measure.pi fun a => Measure.pi (μ a)) := by
  refine integrable_finsetSum _ fun a _ => ?_
  have h (i) : MemLp id 2 (μ a i) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
      (.of_integral_ne_zero (by simp [h1 a i]))
  exact (measurePreserving_eval (fun a => Measure.pi (μ a)) a).integrable_comp_of_integrable
    ((memLp_dotProduct_pi h _).integrable_sq.div_const 2)

private lemma integrable_max_sum_half_sq_patternField {μ : Fin M → Fin N → Measure ℝ}
    [∀ a i, IsProbabilityMeasure (μ a i)] (h1 : ∀ a i, ∫ y, y ^ 2 ∂μ a i = 1) :
    Integrable (fun x => Function.max (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2))
      (Measure.pi fun a => Measure.pi (μ a)) := by
  refine integrable_max_of_integrable_log_sum_exp (fun σ => ?_) ?_
  · exact (integrable_sum_half_sq_patternField h1 σ).aemeasurable
  · exact integrable_log_sum_exp (integrable_sum_half_sq_patternField h1)

/-- The mean of the squared field of a pattern `a` at a configuration which is chosen as a function
of another pattern. -/
private lemma integral_sq_patternField_of_ne {μ : Fin M → Fin N → Measure ℝ}
    [∀ a i, IsProbabilityMeasure (μ a i)] (hN : N ≠ 0) {a a₀ : Fin M} (ha : a₀ ≠ a)
    (h0 : ∀ i, ∫ y, y ∂μ a i = 0) (h1 : ∀ i, ∫ y, y ^ 2 ∂μ a i = 1)
    {s : (Fin N → ℝ) → Fin N → ℤˣ} (hs : Measurable s) :
    ∫ x, patternField[N, s (x a₀), x a] ^ 2 ∂(Measure.pi fun a => Measure.pi (μ a)) = 1 := by
  set ν : Fin M → Measure (Fin N → ℝ) := fun a => Measure.pi (μ a)
  have hind : IndepFun (fun x : Fin M → Fin N → ℝ => x a₀) (fun x => x a) (Measure.pi ν) :=
    (iIndepFun_pi (μ := ν) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun ha
  have he (a : Fin M) : AEMeasurable (fun x : Fin M → Fin N → ℝ => x a) (Measure.pi ν) :=
    (measurable_pi_apply a).aemeasurable
  have hmap : (Measure.pi ν).map (fun x => (x a₀, x a)) = (ν a₀).prod (ν a) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (he a₀) (he a)).1 hind,
      (measurePreserving_eval ν a₀).map_eq, (measurePreserving_eval ν a).map_eq]
  set F : (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun p => patternField[N, s p.1, p.2] ^ 2 with hF
  have hFm : Measurable F := by
    simp only [hF, dotProduct]
    fun_prop
  have hint : Integrable F ((ν a₀).prod (ν a)) := by
    have hL (i) : MemLp id 2 (μ a i) :=
      (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
        (.of_integral_ne_zero (by simp [h1 i]))
    have hbound : Integrable (fun y : Fin N → ℝ => (∑ i, (√(N : ℝ))⁻¹ * |y i|) ^ 2) (ν a) :=
      (memLp_finsetSum _ fun i _ => (((hL i).comp_measurePreserving
        (measurePreserving_eval (μ a) i)).abs.const_mul _)).integrable_sq
    refine (hbound.comp_snd (ν a₀)).mono' hFm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [hF, norm_pow, Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans_eq ?_) 2
    refine sum_congr rfl fun i _ => ?_
    rcases Int.units_eq_one_or (s p.1 i) with h | h <;> simp [h, abs_mul]
  have hin (y : Fin N → ℝ) : ∫ z, F (y, z) ∂ν a = 1 := by
    refine (integral_sq_sum_mul_pi h0 h1 fun i => (√(N : ℝ))⁻¹ * ((s y i : ℤ) : ℝ)).trans ?_
    have h (i) : ((√(N : ℝ))⁻¹ * ((s y i : ℤ) : ℝ)) ^ 2 = (N : ℝ)⁻¹ := by
      rcases Int.units_eq_one_or (s y i) with h | h <;> simp [h]
    simp [h, hN]
  change ∫ x, F (x a₀, x a) ∂Measure.pi ν = 1
  rw [← integral_map (φ := fun x : Fin M → Fin N → ℝ => (x a₀, x a)) (by fun_prop)
    hFm.aestronglyMeasurable, hmap, integral_prod F hint]
  simp [hin]

/-- The second moment of `∑ i, |x i|` is at least `(n m)²`, if `𝔼 |x i| ≥ m ≥ 0`. -/
private lemma sq_card_mul_le_integral_sq_sum_abs {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (h1 : ∀ i, ∫ y, y ^ 2 ∂μ i = 1) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ i, m ≤ ∫ y, |y| ∂μ i) :
    (Fintype.card ι * m) ^ 2 ≤ ∫ x, (∑ i, |x i|) ^ 2 ∂Measure.pi μ := by
  have hL (i) : MemLp id 2 (μ i) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
      (.of_integral_ne_zero (by simp [h1 i]))
  have hLi (i) : MemLp (fun x : ι → ℝ => |x i|) 2 (Measure.pi μ) :=
    ((hL i).comp_measurePreserving (measurePreserving_eval μ i)).abs
  have hS : MemLp (fun x : ι → ℝ => ∑ i, |x i|) 2 (Measure.pi μ) :=
    memLp_finsetSum _ fun i _ => hLi i
  have hmean : Fintype.card ι * m ≤ ∫ x, ∑ i, |x i| ∂Measure.pi μ := by
    rw [integral_finsetSum _ fun i _ => (hLi i).integrable one_le_two, ← card_univ,
      ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun i _ => (hm i).trans_eq ?_
    exact (integral_comp_eval (μ := μ) (i := i) (f := fun y => |y|)
      (hL i).aestronglyMeasurable.norm).symm
  refine (pow_le_pow_left₀ (by positivity) hmean 2).trans ?_
  have h := variance_nonneg (fun x : ι → ℝ => ∑ i, |x i|) (Measure.pi μ)
  rw [variance_eq_sub hS, sub_nonneg] at h
  exact h

/-- The squared field of a pattern at the configuration of its signs. -/
private lemma sq_patternField_sign (y : Fin N → ℝ) :
    patternField[N, (fun i => if 0 ≤ y i then 1 else -1 : Fin N → ℤˣ), y] ^ 2 =
      (N : ℝ)⁻¹ * (∑ i, |y i|) ^ 2 := by
  have h (i) : (((if 0 ≤ y i then 1 else -1 : ℤˣ) : ℤ) : ℝ) * y i = |y i| := by
    by_cases hi : 0 ≤ y i
    · simp [hi, abs_of_nonneg hi]
    · simp [hi, abs_of_neg (not_le.1 hi)]
  simp only [dotProduct, mul_assoc, h, ← mul_sum]
  rw [mul_pow, inv_pow, sq_sqrt N.cast_nonneg]

/-- **The energy of a stored pattern.** If `𝔼 |x i| ≥ m ≥ 0` for the entries of the pattern `a₀`,
then the mean of the largest energy is at least `(N m² + M - 1) / 2`: take `σ` to be the signs of
the pattern `a₀`. -/
theorem le_integral_max_sum_half_sq_patternField {μ : Fin M → Fin N → Measure ℝ}
    [∀ a i, IsProbabilityMeasure (μ a i)] (hN : N ≠ 0) (a₀ : Fin M)
    (h0 : ∀ a i, ∫ y, y ∂μ a i = 0) (h1 : ∀ a i, ∫ y, y ^ 2 ∂μ a i = 1)
    {m : ℝ} (hm0 : 0 ≤ m) (hm : ∀ i, m ≤ ∫ y, |y| ∂μ a₀ i) :
    (N * m ^ 2 + (M - 1 : ℝ)) / 2 ≤ ∫ x, Function.max (fun σ : Fin N → ℤˣ =>
      ∑ a, patternField[N, σ, x a] ^ 2 / 2) ∂(Measure.pi fun a => Measure.pi (μ a)) := by
  set s : (Fin N → ℝ) → Fin N → ℤˣ := fun y i => if 0 ≤ y i then 1 else -1 with hsdef
  have hsm : Measurable s := Measurable.of_eval fun i =>
    Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i))
      measurable_const measurable_const
  set ρ := Measure.pi fun a => Measure.pi (μ a) with hρ
  have hself (y : Fin N → ℝ) : patternField[N, s y, y] ^ 2 = (N : ℝ)⁻¹ * (∑ i, |y i|) ^ 2 :=
    sq_patternField_sign y
  have hstored : N * m ^ 2 ≤ ∫ x, patternField[N, s (x a₀), x a₀] ^ 2 ∂ρ := by
    have h : ∫ x, patternField[N, s (x a₀), x a₀] ^ 2 ∂ρ =
        (N : ℝ)⁻¹ * ∫ y, (∑ i, |y i|) ^ 2 ∂Measure.pi (μ a₀) := by
      simp only [hself]
      rw [integral_const_mul, integral_comp_eval (μ := fun a => Measure.pi (μ a)) (i := a₀)
        (f := fun y : Fin N → ℝ => (∑ i, |y i|) ^ 2) ?_]
      exact ((Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).norm).pow_const
        2).aestronglyMeasurable
    rw [h, le_inv_mul_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (sq_card_mul_le_integral_sq_sum_abs (h1 a₀) hm0 hm)
    rw [Fintype.card_fin]
    ring
  have hint (a : Fin M) : Integrable (fun x => patternField[N, s (x a₀), x a] ^ 2 / 2) ρ := by
    refine (integrable_finsetSum univ fun σ _ => integrable_sum_half_sq_patternField h1 σ).mono'
      (by
        simp only [dotProduct]
        exact Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine (single_le_sum (f := fun b => patternField[N, s (x a₀), x b] ^ 2 / 2)
      (fun _ _ => by positivity) (mem_univ a)).trans ?_
    exact single_le_sum (f := fun σ : Fin N → ℤˣ => ∑ b, patternField[N, σ, x b] ^ 2 / 2)
      (fun _ _ => by positivity) (mem_univ (s (x a₀)))
  have hsum : (N * m ^ 2 + (M - 1 : ℝ)) / 2 ≤
      ∫ x, ∑ a, patternField[N, s (x a₀), x a] ^ 2 / 2 ∂ρ := by
    rw [integral_finsetSum _ fun a _ => hint a, ← add_sum_erase _ _ (mem_univ a₀),
      integral_div, sum_congr rfl fun a ha => by
        rw [integral_div, integral_sq_patternField_of_ne hN (ne_of_mem_erase ha).symm (h0 a)
          (h1 a) hsm]]
    have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.2 fun h => (h ▸ a₀).elim0
    simp only [sum_const, card_erase_of_mem (mem_univ a₀), card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hM, Nat.cast_one]
    linarith
  have hle (x : Fin M → Fin N → ℝ) : ∑ a, patternField[N, s (x a₀), x a] ^ 2 / 2 ≤
      Function.max (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2) :=
    Function.le_max (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2) (s (x a₀))
  have hmaxint : Integrable (fun x => Function.max (fun σ : Fin N → ℤˣ =>
      ∑ a, patternField[N, σ, x a] ^ 2 / 2)) ρ := integrable_max_sum_half_sq_patternField h1
  have hsumint : Integrable (fun x => ∑ a, patternField[N, s (x a₀), x a] ^ 2 / 2) ρ :=
    integrable_finsetSum _ fun a _ => hint a
  exact hsum.trans (integral_mono hsumint hmaxint hle)

/-- The partition function of the energy at the inverse temperature `b` with the weight `1` of each
configuration. -/
private lemma log_sum_exp_mul_sum_half_sq_patternField (b : ℝ) (x : Fin M → Fin N → ℝ) :
    Real.log (∑ σ : Fin N → ℤˣ, Real.exp (b * ∑ a, patternField[N, σ, x a] ^ 2 / 2)) =
      perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x + N * Real.log 2 := by
  have h (σ : Fin N → ℤˣ) : b * ∑ a, patternField[N, σ, x a] ^ 2 / 2 =
      ∑ a, b / 2 * patternField[N, σ, x a] ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by ring
  have hpos : 0 < ∑ σ : Fin N → ℤˣ, Real.exp (∑ a, b / 2 * patternField[N, σ, x a] ^ 2) :=
    sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  rw [perceptronFreeEnergy_def,
    sum_congr rfl fun σ _ => congrArg Real.exp (h σ),
    Real.log_mul (by positivity) hpos.ne', Real.log_inv, Real.log_pow]
  ring

/-- A random sign has all exponential moments. -/
private lemma integrable_exp_mul_abs_rademacherMeasure (K : ℝ) :
    Integrable (fun y => Real.exp (K * |y|)) rademacherMeasure ∧
      ∫ y, Real.exp (K * |y|) ∂rademacherMeasure = Real.exp K := by
  have h : (fun y => Real.exp (K * |y|)) =ᵐ[rademacherMeasure] fun _ => Real.exp K :=
    HasLaw.id.ae_norm_eq_one_of_rademacherMeasure.mono fun y (hy : |y| = 1) => by simp [hy]
  exact ⟨(integrable_const _).congr h.symm, by simp [integral_congr_ae h]⟩

/-- The largest energy converges to the infimum over `b` of `b⁻¹ (P b + log 2)`, if `P b` is the
limit of the free energy per spin at the inverse temperature `b`. -/
private lemma tendsto_integral_abs_max_half_mul_sq_sub_iInf (hα : 0 < α) {P : ℝ → ℝ}
    (hP : ∀ b : ℝ, Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1,
      (teacherParisiValue (Measure.dirac ()) (fun _ _ y => min (b / 2 * y ^ 2) K) α s +
        b / 2 * (s : ℝ) ^ 2)) atTop (𝓝 (P b)))
    {M : ℕ → ℕ} {μ : ∀ N, ℕ → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)]
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (h0 : ∀ N a i, ∫ y, y ∂μ N a i = 0) (h1 : ∀ N a i, ∫ y, y ^ 2 ∂μ N a i = 1)
    (hD : ∀ K : ℝ, ∃ D, ∀ N a i, Integrable (fun y => Real.exp (K * |y|)) (μ N a i) ∧
      ∫ y, Real.exp (K * |y|) ∂μ N a i ≤ D) (hs : ∀ N i, ∀ᵐ y ∂μ N 0 i, |y| = 1) :
    (∀ b > 0, (⨅ γ : Ioi (0 : ℝ), (γ : ℝ)⁻¹ * (P γ + Real.log 2)) - b⁻¹ * P b ∈
        Icc 0 (b⁻¹ * Real.log 2)) ∧
      Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
          ∑ a, patternField[N, σ, x a] ^ 2 / 2) -
            ⨅ γ : Ioi (0 : ℝ), (γ : ℝ)⁻¹ * (P γ + Real.log 2)|
          ∂(Measure.pi fun a : Fin (M N) => Measure.pi fun i : Fin N => μ N a i)) atTop (𝓝 0) := by
  have hC : ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * Real.log (Fintype.card (Fin N → ℤˣ)) ≤ Real.log 2 := by
    filter_upwards [eventually_ne_atTop 0] with N hN
    rw [Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_pow, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN)]
  let ρ := fun N => Measure.pi fun a : Fin (M N) => Measure.pi fun i : Fin N => μ N a i
  let H := fun (N : ℕ) (x : Fin (M N) → Fin N → ℝ) (σ : Fin N → ℤˣ) =>
    ∑ a, patternField[N, σ, x a] ^ 2 / 2
  have hint (b : ℝ) (_ : 0 < b) : ∀ᶠ N in atTop,
      Integrable (fun x => Real.log (∑ σ, Real.exp (b * H N x σ))) (ρ N) :=
    .of_forall fun N => integrable_log_sum_exp fun σ =>
      (integrable_sum_half_sq_patternField (fun a i => h1 N a i) σ).const_mul b
  have hlim (b : ℝ) (hb : 0 < b) : Tendsto (fun N : ℕ => ∫ x,
      |(N : ℝ)⁻¹ * Real.log (∑ σ, Real.exp (b * H N x σ)) - (P b + Real.log 2)| ∂ρ N)
      atTop (𝓝 0) := by
    refine (tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_sub_of_integral_exp_le hb.le
      (hP b) hα hM h0 h1 hD hs).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [H, log_sum_exp_mul_sum_half_sq_patternField]
    rw [mul_add, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN), add_sub_add_right_eq_sub]
  have hc : ∀ᶠ N : ℕ in atTop, (0 : ℝ) ≤ (N : ℝ)⁻¹ := .of_forall fun _ => by positivity
  refine ⟨fun b hb => ?_, tendsto_integral_abs_mul_max_sub_iInf (μ := ρ) (H := H)
    (c := fun N : ℕ => (N : ℝ)⁻¹) (F := fun b => P b + Real.log 2) hint hc hC hlim⟩
  have hmean (b : ℝ) (hb : 0 < b) : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∫ x, Real.log (∑ σ, Real.exp (b * H N x σ)) ∂ρ N) atTop (𝓝 (P b + Real.log 2)) := by
    simpa only [integral_const_mul] using tendsto_integral_of_tendsto_integral_norm_sub
      ((hint b hb).mono fun N h => h.const_mul (N : ℝ)⁻¹) (hlim b hb)
  have h := inv_mul_sub_iInf_mem_Icc hint hc hC hmean hb
  rw [mul_add] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- **The lower bound for the largest energy.** Let `M N / N → α > 0`, let the entries have mean
`0` and variance `1`, and let `𝔼 |x| ≥ m ≥ 0` for the entries of one pattern. If the largest energy
per spin converges in `L¹` to `E`, then `E ≥ (m² + α) / 2`. -/
theorem sq_add_half_le_of_tendsto_integral_abs_max (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {μ : ∀ N, ℕ → Fin N → Measure ℝ}
    [∀ N a i, IsProbabilityMeasure (μ N a i)] (h0 : ∀ N a i, ∫ y, y ∂μ N a i = 0)
    (h1 : ∀ N a i, ∫ y, y ^ 2 ∂μ N a i = 1) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ N i, m ≤ ∫ y, |y| ∂μ N 0 i) {E : ℝ}
    (hE : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E|
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi fun i : Fin N => μ N a i))
      atTop (𝓝 0)) : (m ^ 2 + α) / 2 ≤ E := by
  have hmax (N : ℕ) : Integrable (fun x => (N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
      ∑ a, patternField[N, σ, x a] ^ 2 / 2))
      (Measure.pi fun a : Fin (M N) => Measure.pi fun i : Fin N => μ N a i) :=
    (integrable_max_sum_half_sq_patternField fun a i => h1 N a i).const_mul _
  have hmean := tendsto_integral_of_tendsto_integral_norm_sub (.of_forall hmax) hE
  have hlow : Tendsto (fun N : ℕ => m ^ 2 / 2 + ((M N : ℝ) / N - (N : ℝ)⁻¹) / 2) atTop
      (𝓝 ((m ^ 2 + α) / 2)) := by
    have h := ((hM.sub (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).div_const 2).const_add
      (m ^ 2 / 2)
    rwa [sub_zero, ← add_div] at h
  refine le_of_tendsto_of_tendsto hlow hmean ?_
  filter_upwards [eventually_ne_atTop 0, hM.eventually (eventually_gt_nhds hα)] with N hN hpos
  have hM0 : M N ≠ 0 := fun h => by simp [h] at hpos
  have h := le_integral_max_sum_half_sq_patternField
    (μ := fun (a : Fin (M N)) (i : Fin N) => μ N a i) hN ⟨0, Nat.pos_of_ne_zero hM0⟩
    (fun a i => h0 N a i) (fun a i => h1 N a i) hm0 fun i => hm N i
  rw [integral_const_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (inv_nonneg.2 N.cast_nonneg))
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  field_simp

/-- The energy of a configuration is a convex function of the patterns. -/
private lemma convexOn_mul_sum_half_sq_patternField {c : ℝ} (hc : 0 ≤ c) (σ : Fin N → ℤˣ) :
    ConvexOn ℝ univ fun x : Fin M → Fin N → ℝ => ∑ a, c * patternField[N, σ, x a] ^ 2 := by
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq => ?_⟩
  simp only [smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have h : patternField[N, σ, (p • x + q • y) a] =
      p * patternField[N, σ, x a] + q * patternField[N, σ, y a] := by
    simp [dotProduct_add, dotProduct_smul]
  rw [h]
  obtain rfl : q = 1 - p := by linarith
  nlinarith [mul_nonneg hc (mul_nonneg (mul_nonneg hp hq)
    (sq_nonneg (patternField[N, σ, x a] - patternField[N, σ, y a])))]

/-- A convex function of the patterns has a larger mean for Gaussian patterns than for the random
signs multiplied by `√(2/π)`. -/
private lemma integral_sqrt_smul_rademacher_le {F : (Fin M → Fin N → ℝ) → ℝ}
    (hF : ConvexOn ℝ univ F) (hint : Integrable F patternLaw[M, N]) :
    ∫ x, F (√(2 / π) • x)
        ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => rademacherMeasure) ≤
      ∫ x, F x ∂patternLaw[M, N] := by
  let e := (MeasurableEquiv.curry (Fin M) (Fin N) ℝ).symm
  have hr := measurePreserving_curry_symm fun (_ : Fin M) (_ : Fin N) => rademacherMeasure
  have hg := measurePreserving_curry_symm fun (_ : Fin M) (_ : Fin N) => gaussianReal 0 1
  let L : (Fin M × Fin N → ℝ) →ₗ[ℝ] (Fin M → Fin N → ℝ) :=
    { toFun := fun y a i => y (a, i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h := (hF.comp_linearMap L).integral_sqrt_smul_pi_rademacherMeasure_le_integral_gaussian
    ((hg.integrable_comp_emb e.measurableEmbedding).1 hint)
  rw [← hr.integral_comp e.measurableEmbedding, ← hg.integral_comp e.measurableEmbedding] at h
  exact h

private lemma patternField_sqrt_smul_sq (σ : Fin N → ℤˣ) (y : Fin N → ℝ) :
    patternField[N, σ, √(2 / π) • y] ^ 2 = 2 / π * patternField[N, σ, y] ^ 2 := by
  rw [dotProduct_smul, smul_eq_mul, mul_pow, sq_sqrt (by positivity)]

/-- **The largest energy for random signs is at most `π / 2` times the one for Gaussian patterns**,
in the mean and for every number of patterns and spins. The energy is convex in the patterns, and
the sign and the absolute value of a Gaussian are independent, so Jensen's inequality applies. The
constant is the best possible (`half_pi_le_of_forall_integral_max_rademacher_le`). -/
theorem integral_max_sum_half_sq_patternField_rademacher_le (M N : ℕ) :
    ∫ x, Function.max (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2)
        ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => rademacherMeasure) ≤
      π / 2 * ∫ x, Function.max (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2)
        ∂patternLaw[M, N] := by
  have hconv : ConvexOn ℝ univ fun x : Fin M → Fin N → ℝ =>
      Function.max fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2 := by
    refine ⟨convex_univ, fun x _ y _ p q hp hq hpq => Finset.sup'_le _ _ fun σ _ => ?_⟩
    have h := (convexOn_mul_sum_half_sq_patternField (M := M) one_half_pos.le σ).2 (mem_univ x)
      (mem_univ y) hp hq hpq
    simp only [one_div_mul_eq_div, smul_eq_mul] at h ⊢
    exact h.trans (add_le_add
      (mul_le_mul_of_nonneg_left (Function.le_max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) σ) hp)
      (mul_le_mul_of_nonneg_left (Function.le_max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, y a] ^ 2 / 2) σ) hq))
  have h := integral_sqrt_smul_rademacher_le hconv (integrable_max_half_mul_sq M N)
  have hs (x : Fin M → Fin N → ℝ) : (Function.max fun σ : Fin N → ℤˣ =>
      ∑ a, patternField[N, σ, (√(2 / π) • x) a] ^ 2 / 2) =
      2 / π * Function.max fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2 := by
    rw [Function.max, Function.max, Finset.mul₀_sup' (by positivity)]
    refine Finset.sup'_congr _ rfl fun σ _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by rw [Pi.smul_apply, patternField_sqrt_smul_sq, mul_div_assoc]
  simp only [hs] at h
  rw [integral_const_mul] at h
  calc _ = π / 2 * (2 / π * _) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- **Random signs at the inverse temperature `b` have at most the free energy of Gaussian patterns
at `π b / 2`**, in the mean and for every number of patterns and spins. -/
theorem integral_perceptronFreeEnergy_rademacher_le {b : ℝ} (hb : 0 ≤ b) (M N : ℕ) :
    ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
        ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => rademacherMeasure) ≤
      ∫ x, perceptronFreeEnergy (fun y => π / 2 * b / 2 * y ^ 2) x ∂patternLaw[M, N] := by
  have hconv : ConvexOn ℝ univ
      fun x : Fin M → Fin N → ℝ => perceptronFreeEnergy (fun y => π / 2 * b / 2 * y ^ 2) x := by
    let _ : MeasurableSpace (Fin N → ℤˣ) := ⊤
    have h := convexOn_log_integral_exp (μ := Measure.count)
      (Φ := fun (x : Fin M → Fin N → ℝ) (σ : Fin N → ℤˣ) =>
        -Real.log (2 ^ N) + ∑ a, π / 2 * b / 2 * patternField[N, σ, x a] ^ 2) convex_univ
      (fun σ => (convexOn_const _ convex_univ).add
        (convexOn_mul_sum_half_sq_patternField (by positivity) σ)) (fun _ _ => .of_finite)
    refine h.congr fun x _ => ?_
    simp only [integral_count, perceptronFreeEnergy_eq_log_sum_exp]
  have hint : Integrable (fun y : ℝ => π / 2 * b / 2 * y ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq.const_mul _
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun x => ?_))
    (integral_sqrt_smul_rademacher_le hconv
      (integrable_perceptronFreeEnergy_of_integrable hint N M))
  simp only [perceptronFreeEnergy_def, Pi.smul_apply, patternField_sqrt_smul_sq]
  refine congrArg (fun t => Real.log ((2 ^ N)⁻¹ * t)) (sum_congr rfl fun σ _ => ?_)
  refine congrArg Real.exp (sum_congr rfl fun a _ => ?_)
  field_simp

/-- **The largest energy of the Hopfield model.** Let the entries of the patterns be independent
with mean `0`, variance `1` and `𝔼 exp (K |x|)` bounded for every `K`, let one pattern have the
entries
`±1`, and let `M N / N → α > 0`. The largest value over `σ` of `∑ a, (N^{-1/2} σ · x a)² / 2`,
divided by `N`, converges in `L¹` to a constant `E`, which does not depend on the laws of the
entries. Moreover `E ≥ (1 + α) / 2`, and `E` is above `b⁻¹ P` by at most `b⁻¹ log 2` if `P` is the
limit of the free energy per spin at the inverse temperature `b > 0`. -/
theorem exists_tendsto_integral_abs_max_half_mul_sq_of_integral_exp_le (hα : 0 < α) :
    ∃ E : ℝ, (1 + α) / 2 ≤ E ∧
      (∀ b > 0, ∀ P : ℝ, Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1,
        (teacherParisiValue (Measure.dirac ()) (fun _ _ y => min (b / 2 * y ^ 2) K) α s +
          b / 2 * (s : ℝ) ^ 2)) atTop (𝓝 P) → E - b⁻¹ * P ∈ Icc 0 (b⁻¹ * Real.log 2)) ∧
      ∀ (M : ℕ → ℕ) (μ : ∀ N, ℕ → Fin N → Measure ℝ) [∀ N a i, IsProbabilityMeasure (μ N a i)],
        Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        (∀ N a i, ∫ y, y ∂μ N a i = 0) → (∀ N a i, ∫ y, y ^ 2 ∂μ N a i = 1) →
        (∀ K : ℝ, ∃ D, ∀ N a i, Integrable (fun y => Real.exp (K * |y|)) (μ N a i) ∧
          ∫ y, Real.exp (K * |y|) ∂μ N a i ≤ D) → (∀ N i, ∀ᵐ y ∂μ N 0 i, |y| = 1) →
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
          ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E|
          ∂(Measure.pi fun a : Fin (M N) => Measure.pi fun i : Fin N => μ N a i)) atTop (𝓝 0) := by
  choose P hP _ using fun b : ℝ =>
    exists_tendsto_integral_abs_log_sum_exp_add_overlap_half_mul_sq_sub
      (e := fun s => b / 2 * s ^ 2) b hα (by fun_prop)
  obtain ⟨-, h2, h3⟩ := moments_rademacherMeasure
  have hrad := tendsto_integral_abs_max_half_mul_sq_sub_iInf hα hP
    (M := fun N => ⌊α * N⌋₊) (μ := fun _ _ _ => rademacherMeasure)
    (tendsto_natFloor_mul_natCast_div hα.le) (fun _ _ _ => h2) (fun _ _ _ => h3)
    (fun K => ⟨Real.exp K, fun _ _ _ => ⟨(integrable_exp_mul_abs_rademacherMeasure K).1,
      (integrable_exp_mul_abs_rademacherMeasure K).2.le⟩⟩)
    fun _ _ => HasLaw.id.ae_norm_eq_one_of_rademacherMeasure
  have hr : ∀ᵐ y ∂rademacherMeasure, |y| = 1 := HasLaw.id.ae_norm_eq_one_of_rademacherMeasure
  have hlow := sq_add_half_le_of_tendsto_integral_abs_max hα
    (tendsto_natFloor_mul_natCast_div hα.le) (μ := fun _ _ _ => rademacherMeasure)
    (fun _ _ _ => h2) (fun _ _ _ => h3) zero_le_one
    (fun _ _ => by simp [integral_congr_ae hr]) hrad.2
  rw [one_pow] at hlow
  exact ⟨_, hlow, fun b hb P' hP' => tendsto_nhds_unique (hP b) hP' ▸ hrad.1 b hb,
    fun M μ _ hM h0 h1 hD hs =>
      (tendsto_integral_abs_max_half_mul_sq_sub_iInf hα hP hM h0 h1 hD hs).2⟩

/-- An inequality between the means of the largest energies passes to the limits. -/
private lemma le_mul_of_forall_integral_max_rademacher_le {c : ℝ}
    (hc : ∀ M N : ℕ, ∫ x, Function.max (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2)
        ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => rademacherMeasure) ≤
      c * ∫ x, Function.max (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2)
        ∂patternLaw[M, N]) {M : ℕ → ℕ} {E E_G : ℝ}
    (hE : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E|
        ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => rademacherMeasure))
        atTop (𝓝 0))
    (hG : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E_G| ∂patternLaw[M N, N]) atTop (𝓝 0)) :
    E ≤ c * E_G := by
  have h1 := tendsto_integral_of_tendsto_integral_norm_sub (.of_forall fun N : ℕ =>
    (integrable_max_sum_half_sq_patternField fun _ _ =>
      moments_rademacherMeasure.2.2).const_mul (N : ℝ)⁻¹) hE
  have h2 := tendsto_integral_of_tendsto_integral_norm_sub (.of_forall fun N : ℕ =>
    (integrable_max_half_mul_sq _ N).const_mul (N : ℝ)⁻¹) hG
  refine le_of_tendsto_of_tendsto' h1 (h2.const_mul c) fun N => ?_
  rw [integral_const_mul, integral_const_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hc _ N) (by positivity)

/-- **Two-sided bounds for the largest energy.** Let `M N / N → α > 0`. The largest energy per spin
converges in `L¹` to `E_G` for Gaussian patterns and to `E` for random signs, and
`(2/π + α) / 2 ≤ E_G ≤ (√α + √(2/π))² / 2` and `(1 + α) / 2 ≤ E ≤ π / 2 * E_G`. So
`E ≤ (1 + √(π α / 2))² / 2`. For `α → 0` the lower and the upper bounds meet: `E_G → 1 / π`,
`E → 1 / 2`, and the factor `π / 2` cannot be improved. -/
theorem exists_tendsto_integral_abs_max_half_mul_sq_mem_Icc (hα : 0 < α) :
    ∃ E E_G : ℝ, E_G ∈ Icc ((2 / π + α) / 2) ((√α + √(2 / π)) ^ 2 / 2) ∧
      E ∈ Icc ((1 + α) / 2) (π / 2 * E_G) ∧ E ≤ (1 + √(π * α / 2)) ^ 2 / 2 ∧
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
      Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E|
        ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => rademacherMeasure))
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E_G| ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  obtain ⟨E, hE, -, hlim⟩ := exists_tendsto_integral_abs_max_half_mul_sq_of_integral_exp_le hα
  obtain ⟨E_G, hG, -, hlimG⟩ := exists_tendsto_integral_abs_max_half_mul_sq hα
  obtain ⟨-, h2, h3⟩ := moments_rademacherMeasure
  have hr : ∀ᵐ y ∂rademacherMeasure, |y| = 1 := HasLaw.id.ae_norm_eq_one_of_rademacherMeasure
  have hlimE (M : ℕ → ℕ) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :=
    hlim M (fun _ _ _ => rademacherMeasure) hM (fun _ _ _ => h2) (fun _ _ _ => h3)
      (fun K => ⟨Real.exp K, fun _ _ _ => ⟨(integrable_exp_mul_abs_rademacherMeasure K).1,
        (integrable_exp_mul_abs_rademacherMeasure K).2.le⟩⟩) fun _ _ => hr
  have hM := tendsto_natFloor_mul_natCast_div hα.le
  have hGlow := sq_add_half_le_of_tendsto_integral_abs_max hα hM
    (μ := fun _ _ _ => gaussianReal 0 1) (fun _ _ _ => integral_id_gaussianReal)
    (fun _ _ _ => by simpa using integral_sq_gaussianReal 0 1) (m := √(2 / π)) (by positivity)
    (fun _ _ => by simpa using (integral_abs_gaussianReal 1).symm.le) (hlimG _ hM)
  rw [sq_sqrt (by positivity)] at hGlow
  have hle : E ≤ π / 2 * E_G := le_mul_of_forall_integral_max_rademacher_le
    integral_max_sum_half_sq_patternField_rademacher_le (hlimE _ hM) (hlimG _ hM)
  refine ⟨E, E_G, ⟨hGlow, hG⟩, ⟨hE, hle⟩, ?_, fun M hM => ⟨hlimE M hM, hlimG M hM⟩⟩
  refine hle.trans ((mul_le_mul_of_nonneg_left hG (by positivity)).trans_eq ?_)
  have h : 1 + √(π * α / 2) = √(π / 2) * (√α + √(2 / π)) := by
    rw [mul_add, ← sqrt_mul (by positivity), ← sqrt_mul (by positivity),
      show π / 2 * (2 / π) = 1 by field_simp, sqrt_one, add_comm,
      show π / 2 * α = π * α / 2 by ring]
  rw [h, mul_pow, sq_sqrt (by positivity)]
  ring

/-- **The factor `π / 2` is the best possible** in
`integral_max_sum_half_sq_patternField_rademacher_le`: the limits for `N → ∞` have the ratio
`π / 2` for `α → 0`. -/
theorem half_pi_le_of_forall_integral_max_rademacher_le {c : ℝ}
    (hc : ∀ M N : ℕ, ∫ x, Function.max (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2)
        ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => rademacherMeasure) ≤
      c * ∫ x, Function.max (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2)
        ∂patternLaw[M, N]) : π / 2 ≤ c := by
  have hbound (α : ℝ) (hα : 0 < α) : 1 + α ≤ c * (√α + √(2 / π)) ^ 2 := by
    obtain ⟨E, E_G, hG, hE, -, hlim⟩ := exists_tendsto_integral_abs_max_half_mul_sq_mem_Icc hα
    have h := hlim _ (tendsto_natFloor_mul_natCast_div hα.le)
    have hle := le_mul_of_forall_integral_max_rademacher_le hc h.1 h.2
    have hG0 : 0 < E_G := lt_of_lt_of_le (by positivity) hG.1
    have hc0 : 0 < c := pos_of_mul_pos_left (lt_of_lt_of_le (by linarith) (hE.1.trans hle)) hG0.le
    nlinarith [mul_le_mul_of_nonneg_left hG.2 hc0.le, hE.1]
  have hcont : Continuous fun α : ℝ => c * (√α + √(2 / π)) ^ 2 - (1 + α) := by fun_prop
  have h0 := ge_of_tendsto ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun α (hα : α ∈ Set.Ioi 0) => sub_nonneg.2 (hbound α hα))
  rw [sqrt_zero, zero_add, add_zero, sq_sqrt (by positivity), ← mul_div_assoc, sub_nonneg,
    le_div_iff₀ pi_pos] at h0
  linarith

/-- **More patterns increase the mean of the largest energy** by at least `1 / 2` for each pattern,
if the entries are independent with mean `0` and variance `1`. -/
theorem integral_max_sum_half_sq_patternField_add_le {K : ℕ} (hN : N ≠ 0)
    {μ : Fin (M + K) → Fin N → Measure ℝ} [∀ a i, IsProbabilityMeasure (μ a i)]
    (h0 : ∀ a i, ∫ y, y ∂μ a i = 0) (h1 : ∀ a i, ∫ y, y ^ 2 ∂μ a i = 1) :
    ∫ x, Function.max (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2)
        ∂(Measure.pi fun a : Fin M => Measure.pi (μ (Fin.castAdd K a))) + (K : ℝ) / 2 ≤
      ∫ x, Function.max (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2)
        ∂(Measure.pi fun a => Measure.pi (μ a)) := by
  have hint (a) (σ : Fin N → ℤˣ) :
      Integrable (fun y : Fin N → ℝ => patternField[N, σ, y] ^ 2 / 2) (Measure.pi (μ a)) :=
    (memLp_dotProduct_pi (fun i => (memLp_two_iff_integrable_sq
      measurable_id.aestronglyMeasurable).2 (.of_integral_ne_zero (by simp [h1 a i])))
      _).integrable_sq.div_const 2
  have h := integral_max_sum_add_le_integral_max_sum finSumFinEquiv
    (μ := fun a => Measure.pi (μ a)) (c := 1 / 2)
    (u := fun _ (σ : Fin N → ℤˣ) y => patternField[N, σ, y] ^ 2 / 2) hint fun j σ => by
      rw [integral_div]
      refine (congrArg (· / 2) ((integral_sq_sum_mul_pi (h0 _) (h1 _) _).trans ?_)).ge
      have h (i) : ((√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) ^ 2 = (N : ℝ)⁻¹ := by
        rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
      simp [h, hN]
  simpa only [finSumFinEquiv_apply_left, Fintype.card_fin, mul_one_div] using h

/-- **The limit of the largest energy minus `α / 2` increases with the load `α`.** Let
`M N / N → α` and `M' N / N → α'` with `α < α'`, for the same independent entries with mean `0` and
variance `1`. If the largest energies per spin converge in `L¹` to `E` and `E'`, then
`E - α / 2 ≤ E' - α' / 2`. So the loads with `E < (1 + α) / 2` form an interval that starts at
`0`. -/
theorem sub_half_le_sub_half_of_tendsto_integral_abs_max {α' : ℝ} (hα : α < α') {M M' : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hM' : Tendsto (fun N : ℕ => (M' N : ℝ) / N) atTop (𝓝 α')) {μ : ∀ N, ℕ → Fin N → Measure ℝ}
    [∀ N a i, IsProbabilityMeasure (μ N a i)] (h0 : ∀ N a i, ∫ y, y ∂μ N a i = 0)
    (h1 : ∀ N a i, ∫ y, y ^ 2 ∂μ N a i = 1) {E E' : ℝ}
    (hE : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E|
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi fun i : Fin N => μ N a i)) atTop (𝓝 0))
    (hE' : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E'|
        ∂(Measure.pi fun a : Fin (M' N) => Measure.pi fun i : Fin N => μ N a i)) atTop (𝓝 0)) :
    E - α / 2 ≤ E' - α' / 2 := by
  have hmean {L : ℕ → ℕ} {F : ℝ} (h : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ *
      Function.max (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2) - F|
      ∂(Measure.pi fun a : Fin (L N) => Measure.pi fun i : Fin N => μ N a i)) atTop (𝓝 0)) :=
    tendsto_integral_of_tendsto_integral_norm_sub (.of_forall fun N =>
      (integrable_max_sum_half_sq_patternField fun a i => h1 N a i).const_mul (N : ℝ)⁻¹) h
  refine le_of_tendsto_of_tendsto ((hmean hE).sub (hM.div_const 2))
    ((hmean hE').sub (hM'.div_const 2)) ?_
  filter_upwards [eventually_ne_atTop 0, hM.eventually_lt hM' hα] with N hN hlt
  have hN0 : (0 : ℝ) < N := by positivity
  rw [div_lt_div_iff_of_pos_right hN0, Nat.cast_lt] at hlt
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le hlt.le
  simp only [integral_const_mul]
  rw [hK]
  have h := integral_max_sum_half_sq_patternField_add_le (M := M N) (K := K) hN
    (μ := fun a i => μ N a i) (fun a i => h0 N a i) fun a i => h1 N a i
  simp only [Fin.val_castAdd] at h
  have h2 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hN0.le)
  push_cast
  linear_combination h2

/-- **Random signs have a larger energy than Gaussian patterns** at a small load. Let
`0 < α < 0.055` and `M N / N → α`. The largest energy per spin converges in `L¹` to `E_G` for
Gaussian patterns and to `E` for random signs, and `E_G < E`. -/
theorem exists_tendsto_integral_abs_max_half_mul_sq_rademacher_gaussian_lt (hα : 0 < α)
    (h : α < 0.055) :
    ∃ E E_G : ℝ, E_G < E ∧ ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
      Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E|
        ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => rademacherMeasure))
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E_G| ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  obtain ⟨E, E_G, -, hE, -, hlim⟩ := exists_tendsto_integral_abs_max_half_mul_sq_mem_Icc hα
  have hM := tendsto_natFloor_mul_natCast_div hα.le
  exact ⟨E, E_G, (lt_one_add_div_two_of_tendsto_integral_abs_max_half_mul_sq hα h hM
    (hlim _ hM).2).trans_le hE.1, hlim⟩

/-- **Random signs have a larger free energy than Gaussian patterns** at a low temperature, if the
limit `E_G` of the largest energy for Gaussian patterns is less than `(1 + α) / 2`, the energy of a
stored pattern of signs. Precisely, let `b > 0` and `b E_G + log 2 < b (1 + α) / 2`. The free energy
per spin at the inverse temperature `b` converges in `L¹` to `P_G` for Gaussian patterns and to `P`
for random signs, and `P_G < P`. -/
theorem exists_tendsto_integral_abs_perceptronFreeEnergy_rademacher_gaussian_lt (hα : 0 < α)
    {E_G : ℝ} {M₀ : ℕ → ℕ} (hM₀ : Tendsto (fun N : ℕ => (M₀ N : ℝ) / N) atTop (𝓝 α))
    (hE_G : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E_G| ∂patternLaw[M₀ N, N]) atTop (𝓝 0))
    {b : ℝ} (hb0 : 0 < b) (hb : b * E_G + Real.log 2 < b * ((1 + α) / 2)) :
    ∃ P P_G : ℝ, P_G < P ∧ ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
      Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x - P|
        ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => rademacherMeasure))
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x - P_G|
        ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  obtain ⟨E, hE, hEP, -⟩ := exists_tendsto_integral_abs_max_half_mul_sq_of_integral_exp_le hα
  obtain ⟨E', -, hGP, hlim⟩ := exists_tendsto_integral_abs_max_half_mul_sq hα
  obtain rfl : E_G = E' := eq_of_tendsto_integral_norm_sub (E := ℝ) (.of_forall fun N =>
    (integrable_max_half_mul_sq (M₀ N) N).const_mul (N : ℝ)⁻¹) hE_G (hlim M₀ hM₀)
  obtain ⟨P, hP, -⟩ := exists_tendsto_integral_abs_log_sum_exp_add_overlap_half_mul_sq_sub
    (e := fun s => b / 2 * s ^ 2) b hα (by fun_prop)
  obtain ⟨P_G, q, hq, h0q, hqP, hmin⟩ := exists_quadraticPathValue_add_isingEntropy_eq hb0.le hα
  obtain ⟨-, h2, h3⟩ := moments_rademacherMeasure
  have hr : ∀ᵐ y ∂rademacherMeasure, |y| = 1 := HasLaw.id.ae_norm_eq_one_of_rademacherMeasure
  refine ⟨P, P_G, ?_, fun M hM => ⟨?_, ?_⟩⟩
  · have h1 := (hEP b hb0 P hP).2
    have h4 := (hGP b hb0 P_G q hq h0q hqP fun p hp hp0 => (hmin p hp hp0).1).1
    rw [sub_le_iff_le_add, ← mul_add, le_inv_mul_iff₀ hb0] at h1
    rw [sub_nonneg, inv_mul_le_iff₀ hb0] at h4
    linarith [mul_le_mul_of_nonneg_left hE hb0.le]
  · exact tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_sub_of_abs_le hb0.le hP hα hM
      (μ := fun _ _ _ => rademacherMeasure) (fun _ _ _ => h2) (fun _ _ _ => h3)
      (fun _ _ _ => hr.mono fun _ hy => hy.le) fun _ _ => hr
  · exact tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_of_isMinimizer hb0.le hα hq h0q hqP
      (fun p hp hp0 => (hmin p hp hp0).1) hM

/-- **Explicit loads and temperatures** for the hypothesis of
`exists_tendsto_integral_abs_perceptronFreeEnergy_rademacher_gaussian_lt`: it holds in each of two
regions.

* `α < (π - 2)² / (8π)` and `b > 2 log 2 / (1 + α - (√α + √(2/π))²)`, the region of Ali, Boursier,
  Chen, Ho, Issa and Mourrat, Proposition 1.6.
* `α < 0.055` and `b > log 2 / (0.091635 - 1.66609 α)`. -/
theorem exists_tendsto_integral_abs_max_half_mul_sq_mul_add_log_two_lt (hα : 0 < α) {b : ℝ}
    (h : (α < (π - 2) ^ 2 / (8 * π) ∧ 2 * Real.log 2 / (1 + α - (√α + √(2 / π)) ^ 2) < b) ∨
      (α < 0.055 ∧ Real.log 2 / (0.091635 - 1.66609 * α) < b)) :
    0 < b ∧ ∃ E_G : ℝ, b * E_G + Real.log 2 < b * ((1 + α) / 2) ∧
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
          ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E_G| ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  obtain ⟨E_G, hG, -, hlim⟩ := exists_tendsto_integral_abs_max_half_mul_sq hα
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases h with ⟨h, hb⟩ | ⟨h, hb⟩
  · have hgap : 0 < 1 + α - (√α + √(2 / π)) ^ 2 := by
      linarith [sq_sqrt_add_sqrt_two_div_pi_lt hα.le h]
    have hb0 : 0 < b := lt_trans (div_pos (by positivity) hgap) hb
    rw [div_lt_iff₀ hgap] at hb
    exact ⟨hb0, E_G, by linarith [mul_le_mul_of_nonneg_left hG hb0.le], hlim⟩
  · have hgap : 0 < 0.091635 - 1.66609 * α := by norm_num at h ⊢; linarith
    have hb0 : 0 < b := lt_trans (div_pos h2 hgap) hb
    rw [div_lt_iff₀ hgap] at hb
    have hM := tendsto_natFloor_mul_natCast_div hα.le
    have hE := le_sub_of_tendsto_integral_abs_max_half_mul_sq hα hM (hlim _ hM)
    exact ⟨hb0, E_G, by linarith [mul_le_mul_of_nonneg_left hE hb0.le], hlim⟩

end SpinGlasses
