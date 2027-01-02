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
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ZeroTemperatureFreeEnergy
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.GaussianHopfieldGroundState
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

For Gaussian patterns the limit is at most `(√α + √(2/π))² / 2`. So for
`α < (π - 2)² / (8π)` the largest energy for random signs is larger, and so is the limit of the
free energy if `b > 2 log 2 / (1 + α - (√α + √(2/π))²)`.

## Main results

* `SpinGlasses.exists_tendsto_integral_abs_max_half_mul_sq_of_integral_exp_le`: the limit of the
  largest energy.
* `SpinGlasses.sq_sqrt_add_sqrt_two_div_pi_lt`: the region of the load.
* `SpinGlasses.exists_tendsto_integral_abs_max_half_mul_sq_rademacher_gaussian_lt`: random signs
  have a larger energy than Gaussian patterns.
* `SpinGlasses.exists_tendsto_integral_abs_perceptronFreeEnergy_rademacher_gaussian_lt`: random
  signs have a larger free energy than Gaussian patterns at low temperature.

## References

* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306, Proposition 1.6: the region and the threshold of `b`.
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

/-- **The energy of a stored pattern.** If the entries of the pattern `a₀` are `±1`, then the mean
of the largest energy per spin is at least `1 / 2 + (M - 1) / (2 N)`. -/
private lemma le_integral_max_sum_half_sq_patternField {μ : Fin M → Fin N → Measure ℝ}
    [∀ a i, IsProbabilityMeasure (μ a i)] (hN : N ≠ 0) (a₀ : Fin M)
    (h0 : ∀ a i, ∫ y, y ∂μ a i = 0) (h1 : ∀ a i, ∫ y, y ^ 2 ∂μ a i = 1)
    (hs : ∀ i, ∀ᵐ y ∂μ a₀ i, |y| = 1) :
    (N + (M - 1 : ℝ)) / 2 ≤ ∫ x, Function.max (fun σ : Fin N → ℤˣ =>
      ∑ a, patternField[N, σ, x a] ^ 2 / 2) ∂(Measure.pi fun a => Measure.pi (μ a)) := by
  set s : (Fin N → ℝ) → Fin N → ℤˣ := fun y i => if 0 ≤ y i then 1 else -1 with hsdef
  have hsm : Measurable s := Measurable.of_eval fun i =>
    Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i))
      measurable_const measurable_const
  set ρ := Measure.pi fun a => Measure.pi (μ a) with hρ
  have hae : ∀ᵐ x ∂ρ, patternField[N, s (x a₀), x a₀] ^ 2 = N := by
    have h : ∀ᵐ x ∂ρ, ∀ i, |x a₀ i| = 1 := ae_all_iff.2 fun i =>
      ((measurePreserving_eval (μ a₀) i).comp
        (measurePreserving_eval (fun a => Measure.pi (μ a)) a₀)).quasiMeasurePreserving.ae (hs i)
    filter_upwards [h] with x hx
    have h2 : patternField[N, s (x a₀), x a₀] = (√(N : ℝ))⁻¹ * N := by
      have h3 (i) : ((s (x a₀) i : ℤ) : ℝ) * x a₀ i = 1 := by
        rw [← hx i, hsdef]
        by_cases hi : 0 ≤ x a₀ i
        · simp [hi, abs_of_nonneg hi]
        · simp [hi, abs_of_neg (not_le.1 hi)]
      simp [dotProduct, mul_assoc, h3, mul_comm (N : ℝ)]
    rw [h2, mul_pow, inv_pow, sq_sqrt N.cast_nonneg]
    field_simp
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
  have hsum : ∫ x, ∑ a, patternField[N, s (x a₀), x a] ^ 2 / 2 ∂ρ = (N + (M - 1 : ℝ)) / 2 := by
    rw [integral_finsetSum _ fun a _ => hint a, ← add_sum_erase _ _ (mem_univ a₀),
      integral_div, integral_congr_ae hae, sum_congr rfl fun a ha => by
        rw [integral_div, integral_sq_patternField_of_ne hN (ne_of_mem_erase ha).symm (h0 a)
          (h1 a) hsm]]
    have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.2 fun h => (h ▸ a₀).elim0
    simp [card_erase_of_mem, Nat.cast_sub hM, ρ]
    ring
  have hle (x : Fin M → Fin N → ℝ) : ∑ a, patternField[N, s (x a₀), x a] ^ 2 / 2 ≤
      Function.max (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2) :=
    Function.le_max (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2) (s (x a₀))
  have hmaxint : Integrable (fun x => Function.max (fun σ : Fin N → ℤˣ =>
      ∑ a, patternField[N, σ, x a] ^ 2 / 2)) ρ := integrable_max_sum_half_sq_patternField h1
  have hsumint : Integrable (fun x => ∑ a, patternField[N, s (x a₀), x a] ^ 2 / 2) ρ :=
    integrable_finsetSum _ fun a _ => hint a
  exact hsum.symm.le.trans (integral_mono hsumint hmaxint hle)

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

/-- The largest energy of patterns of random signs has a limit which is at least
`(1 + α) / 2`. -/
private lemma half_one_add_le_of_tendsto_rademacher (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {E : ℝ}
    (hE : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E|
        ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => rademacherMeasure))
      atTop (𝓝 0)) : (1 + α) / 2 ≤ E := by
  obtain ⟨-, h2, h3⟩ := moments_rademacherMeasure
  have hr : ∀ᵐ y ∂rademacherMeasure, |y| = 1 := HasLaw.id.ae_norm_eq_one_of_rademacherMeasure
  have hmax (N : ℕ) : Integrable (fun x => (N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
      ∑ a, patternField[N, σ, x a] ^ 2 / 2))
      (Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => rademacherMeasure) :=
    (integrable_max_sum_half_sq_patternField fun _ _ => h3).const_mul _
  have hmean := tendsto_integral_of_tendsto_integral_norm_sub (.of_forall hmax) hE
  have hlow : Tendsto (fun N : ℕ => 1 / 2 + ((M N : ℝ) / N - (N : ℝ)⁻¹) / 2) atTop
      (𝓝 ((1 + α) / 2)) := by
    have h := ((hM.sub (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).div_const 2).const_add (1 / 2)
    rwa [sub_zero, ← add_div] at h
  refine le_of_tendsto_of_tendsto hlow hmean ?_
  filter_upwards [eventually_ne_atTop 0, hM.eventually (eventually_gt_nhds hα)] with N hN hpos
  have hM0 : M N ≠ 0 := fun h => by simp [h] at hpos
  have h := le_integral_max_sum_half_sq_patternField
    (μ := fun (_ : Fin (M N)) (_ : Fin N) => rademacherMeasure) hN
    ⟨0, Nat.pos_of_ne_zero hM0⟩ (fun _ _ => h2) (fun _ _ => h3) fun _ => hr
  rw [integral_const_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (inv_nonneg.2 N.cast_nonneg))
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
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
  exact ⟨_, half_one_add_le_of_tendsto_rademacher hα (tendsto_natFloor_mul_natCast_div hα.le)
    hrad.2, fun b hb P' hP' => tendsto_nhds_unique (hP b) hP' ▸ hrad.1 b hb,
    fun M μ _ hM h0 h1 hD hs =>
      (tendsto_integral_abs_max_half_mul_sq_sub_iInf hα hP hM h0 h1 hD hs).2⟩

/-- **Random signs have a larger energy than Gaussian patterns** at a small load. Let
`0 < α < (π - 2)² / (8π)` and `M N / N → α`. The largest energy per spin converges in `L¹` to
`E_G` for Gaussian patterns and to `E` for random signs, and `E_G < E`. -/
theorem exists_tendsto_integral_abs_max_half_mul_sq_rademacher_gaussian_lt (hα : 0 < α)
    (h : α < (π - 2) ^ 2 / (8 * π)) :
    ∃ E E_G : ℝ, E_G < E ∧ ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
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
  have hlt := sq_sqrt_add_sqrt_two_div_pi_lt hα.le h
  refine ⟨E, E_G, by linarith, fun M hM => ⟨?_, hlimG M hM⟩⟩
  exact hlim M (fun _ _ _ => rademacherMeasure) hM (fun _ _ _ => h2) (fun _ _ _ => h3)
    (fun K => ⟨Real.exp K, fun _ _ _ => ⟨(integrable_exp_mul_abs_rademacherMeasure K).1,
      (integrable_exp_mul_abs_rademacherMeasure K).2.le⟩⟩) fun _ _ => hr

/-- **Random signs have a larger free energy than Gaussian patterns** at a small load and a low
temperature (Ali, Boursier, Chen, Ho, Issa and Mourrat, Proposition 1.6). Let
`0 < α < (π - 2)² / (8π)`, `b > 2 log 2 / (1 + α - (√α + √(2/π))²)` and `M N / N → α`. The free
energy per spin converges in `L¹` to `P_G` for Gaussian patterns and to `P` for random signs, and
`P_G < P`. -/
theorem exists_tendsto_integral_abs_perceptronFreeEnergy_rademacher_gaussian_lt (hα : 0 < α)
    (h : α < (π - 2) ^ 2 / (8 * π)) {b : ℝ}
    (hb : 2 * Real.log 2 / (1 + α - (√α + √(2 / π)) ^ 2) < b) :
    ∃ P P_G : ℝ, P_G < P ∧ ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
      Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x - P|
        ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => rademacherMeasure))
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x - P_G|
        ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  have hlt := sq_sqrt_add_sqrt_two_div_pi_lt hα.le h
  have hgap : 0 < 1 + α - (√α + √(2 / π)) ^ 2 := by linarith
  have hb0 : 0 < b := lt_trans (div_pos (by positivity) hgap) hb
  rw [div_lt_iff₀ hgap] at hb
  obtain ⟨E, hE, hEP, -⟩ := exists_tendsto_integral_abs_max_half_mul_sq_of_integral_exp_le hα
  obtain ⟨E_G, hG, hGP, -⟩ := exists_tendsto_integral_abs_max_half_mul_sq hα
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
    nlinarith [mul_le_mul_of_nonneg_left hE hb0.le, mul_le_mul_of_nonneg_left hG hb0.le]
  · exact tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_sub_of_abs_le hb0.le hP hα hM
      (μ := fun _ _ _ => rademacherMeasure) (fun _ _ _ => h2) (fun _ _ _ => h3)
      (fun _ _ _ => hr.mono fun _ hy => hy.le) fun _ _ => hr
  · exact tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_of_isMinimizer hb0.le hα hq h0q hqP
      (fun p hp hp0 => (hmin p hp hp0).1) hM

end SpinGlasses
