/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Analysis.Normed.EvenPowENorm
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormPowFour
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.OuterMeasure.BorelCantelli
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.QuadraticEnergyVariance
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.MatrixNormMoment
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldBoundedPatternLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldCondensedPattern
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawUniversality
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PressureDifferentiability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticTruncation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticUniformField
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Convergence of the free energy of the Hopfield model in `L¹` and almost surely

`HopfieldBoundedPatternLimit.lean` proves that the mean free energy per spin converges for patterns
with independent bounded entries. This file bounds the fluctuations. The energy is quadratic in the
entries, and one entry changes it only a little, so the variance of the free energy is at most a
constant times `N`, and the fourth central moment is at most a constant times `N²`. The first bound
gives convergence in `L¹`. The second bound, divided by `N⁴`, is summable, which gives almost sure
convergence for every coupling of the patterns for different `N`.

## Main results

* `SpinGlasses.memLp_and_variance_perceptronFreeEnergy_half_mul_sq_le`,
  `SpinGlasses.lintegral_perceptronFreeEnergy_half_mul_sq_sub_integral_pow_four_le`: the variance
  and the fourth central moment.
* `SpinGlasses.tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_sub_of_abs_le`,
  `SpinGlasses.ae_tendsto_perceptronFreeEnergy_half_mul_sq_of_abs_le`: convergence in `L¹` and
  almost surely if one pattern has the entries `±1`.
* `SpinGlasses.exists_tendsto_integral_rademacher_isLUB`: the limit for random signs as a supremum
  over one uniform field.

## References

* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306, Corollary 1.5: the limit for random signs.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set TauCeti.Probability
open scoped Matrix NNReal Matrix.Norms.L2Operator

namespace SpinGlasses

open scoped IsingPerturbation

variable {b : ℝ} {N m : ℕ}

private theorem sum_sq_coefficient_le (hb : 0 ≤ b) (σ : Fin N → ℤˣ) :
    ∑ i, (√b * ((√N)⁻¹ * ((σ i : ℤ) : ℝ))) ^ 2 ≤ b := by
  simp only [mul_pow √b, Real.sq_sqrt hb, ← Finset.mul_sum]
  exact mul_le_of_le_one_right hb (sum_sq_inv_sqrt_mul_units_le_one (by simp) σ)

/-- The free energy of the Hopfield model as the free energy of a quadratic energy of the matrix of
all entries. -/
private theorem perceptronFreeEnergy_half_mul_sq_eq (hb : 0 ≤ b) :
    perceptronFreeEnergy (fun y => b / 2 * y ^ 2) = fun x : Fin m → Fin N → ℝ =>
      (fun x : Fin m × Fin N → ℝ => Real.log (∫ σ, Real.exp (0 +
        (∑ a, (∑ i, x (a, i) * (√b * ((√N)⁻¹ * ((σ i : ℤ) : ℝ)))) ^ 2) / 2)
          ∂uniformOn (univ : Set (Fin N → ℤˣ))))
        ((MeasurableEquiv.curry (Fin m) (Fin N) ℝ).symm x) := by
  funext x
  rw [perceptronFreeEnergy_eq_log_integral_uniformOn]
  refine congrArg Real.log (integral_congr_ae (.of_forall fun σ => congrArg Real.exp ?_))
  rw [zero_add, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ∑ i, x a i * (√b * ((√N)⁻¹ * ((σ i : ℤ) : ℝ))) = √b * patternField[N, σ, x a] := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine Eq.trans ?_ (congrArg (fun y : ℝ => y ^ 2 / 2) h.symm)
  rw [mul_pow, Real.sq_sqrt hb]
  ring

/-- **The variance of the free energy of the Hopfield model.** Let the entries of `m` patterns be
independent with mean `0` and values in `[-R, R]`. Then the variance of the free energy of `N` spins
is at most `1024 b² R⁴ (1 + N + m)`. -/
theorem memLp_and_variance_perceptronFreeEnergy_half_mul_sq_le (hb : 0 ≤ b)
    {ρ : Fin m → Fin N → Measure ℝ} [∀ a i, IsProbabilityMeasure (ρ a i)] {R : ℝ} (hR0 : 0 < R)
    (h0 : ∀ a i, ∫ y, y ∂ρ a i = 0) (hR : ∀ a i, ∀ᵐ y ∂ρ a i, |y| ≤ R) :
    MemLp (perceptronFreeEnergy fun y => b / 2 * y ^ 2) 2
        (Measure.pi fun a => Measure.pi (ρ a)) ∧
      Var[perceptronFreeEnergy fun y => b / 2 * y ^ 2; Measure.pi fun a => Measure.pi (ρ a)] ≤
        1024 * b ^ 2 * R ^ 4 * (1 + N + m) := by
  have hmp := measurePreserving_curry_symm ρ
  obtain ⟨c, hc, hs⟩ := exists_hasSubgaussianMGF_eval_pi_of_abs_le
    (ρ := fun p : Fin m × Fin N => ρ p.1 p.2) hR0 (fun p => h0 p.1 p.2) fun p => hR p.1 p.2
  obtain ⟨h1, h2, -⟩ := iIndepFun.memLp_and_integral_l2_opNorm_le
    (A := fun x : Fin m × Fin N → ℝ => Matrix.of fun a i => x (a, i))
    (iIndepFun_pi (μ := fun p : Fin m × Fin N => ρ p.1 p.2) (X := fun _ => id)
      fun _ => aemeasurable_id) fun a i => hs (a, i)
  obtain ⟨h3, h4⟩ := memLp_and_variance_log_integral_exp_quadratic_le
    (η := uniformOn (univ : Set (Fin N → ℤˣ))) (w := fun _ => 0) (A := 0) (W := b)
    (v := fun σ i => √b * ((√N)⁻¹ * ((σ i : ℤ) : ℝ))) measurable_const (fun _ => by simp)
    (fun _ => measurable_of_finite _) (sum_sq_coefficient_le hb)
    (fun p => hR p.1 p.2) h1.integrable_sq
  rw [perceptronFreeEnergy_half_mul_sq_eq hb]
  refine ⟨h3.comp_measurePreserving hmp, ?_⟩
  rw [hmp.variance_fun_comp h3.aestronglyMeasurable.aemeasurable]
  refine h4.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
  rw [hc, Fintype.card_fin, Fintype.card_fin]
  ring

/-- **The fourth central moment of the free energy of the Hopfield model.** Let the entries of `m`
patterns be independent with mean `0` and values in `[-R, R]`. Then the fourth central moment of the
free energy of `N` spins is at most `2³⁶ b⁴ R⁸ (1 + N + m)²`. -/
theorem lintegral_perceptronFreeEnergy_half_mul_sq_sub_integral_pow_four_le (hb : 0 ≤ b)
    {ρ : Fin m → Fin N → Measure ℝ} [∀ a i, IsProbabilityMeasure (ρ a i)] {R : ℝ} (hR0 : 0 < R)
    (h0 : ∀ a i, ∫ y, y ∂ρ a i = 0) (hR : ∀ a i, ∀ᵐ y ∂ρ a i, |y| ≤ R) :
    ∫⁻ x, ENNReal.ofReal ((perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x -
        ∫ z, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) z
          ∂Measure.pi fun a => Measure.pi (ρ a)) ^ 4) ∂(Measure.pi fun a => Measure.pi (ρ a)) ≤
      ENNReal.ofReal (2 ^ 36 * b ^ 4 * R ^ 8 * (1 + N + m) ^ 2) := by
  have hmp := measurePreserving_curry_symm ρ
  obtain ⟨h1, h2⟩ := integrable_and_integral_l2_opNorm_pow_four_le_of_abs_le
    (ρ := fun p : Fin m × Fin N => ρ p.1 p.2) hR0 (fun p => h0 p.1 p.2) fun p => hR p.1 p.2
  have h3 := eLpNorm_log_integral_exp_quadratic_sub_integral_sq_le
    (η := uniformOn (univ : Set (Fin N → ℤˣ))) (w := fun _ => 0) (A := 0) (W := b)
    (v := fun σ i => √b * ((√N)⁻¹ * ((σ i : ℤ) : ℝ))) measurable_const (fun _ => by simp)
    (fun _ => measurable_of_finite _) (sum_sq_coefficient_le hb) (fun p => hR p.1 p.2)
    (q := 4) (by norm_num)
  set F : (Fin m × Fin N → ℝ) → ℝ := fun x => Real.log (∫ σ, Real.exp (0 +
    (∑ a, (∑ i, x (a, i) * (√b * ((√N)⁻¹ * ((σ i : ℤ) : ℝ)))) ^ 2) / 2)
      ∂uniformOn (univ : Set (Fin N → ℤˣ))) with hF
  have hFm : Measurable F := by
    refine (StronglyMeasurable.integral_prod_right' (f := fun p : (Fin m × Fin N → ℝ) ×
      (Fin N → ℤˣ) => Real.exp (0 + (∑ a, (∑ i, p.1 (a, i) *
        (√b * ((√N)⁻¹ * ((p.2 i : ℤ) : ℝ)))) ^ 2) / 2)) ?_).measurable.log
    exact Measurable.stronglyMeasurable (by fun_prop)
  rw [ENNReal.ofReal_ofNat 4, (by norm_num : ENNReal.ofReal (4 / 2) = 2)] at h3
  have hnm : AEStronglyMeasurable (fun x : Fin m × Fin N → ℝ => ‖Matrix.of fun a i => x (a, i)‖)
      (Measure.pi fun p => ρ p.1 p.2) :=
    aestronglyMeasurable_l2_opNorm fun a i =>
      (by fun_prop : Measurable fun x : Fin m × Fin N → ℝ => x (a, i)).aemeasurable
  have h4 := lintegral_pow_four_le_of_eLpNorm_sq_le (C := 11 * 4 ^ 2)
    (hFm.sub_const _).aestronglyMeasurable
    (V := fun x => 4 * R ^ 2 * b ^ 2 * ‖Matrix.of fun a i => x (a, i)‖ ^ 2)
    ((hnm.pow 2).const_mul _)
    ((h1.const_mul ((4 * R ^ 2 * b ^ 2) ^ 2)).congr (.of_forall fun x => (mul_pow _ _ 2).symm))
    (by norm_num) h3
  have h5 : ∫ z, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) z
      ∂Measure.pi (fun a => Measure.pi (ρ a)) =
        ∫ x, F x ∂Measure.pi fun p : Fin m × Fin N => ρ p.1 p.2 := by
    rw [perceptronFreeEnergy_half_mul_sq_eq hb]
    exact hmp.integral_comp' F
  rw [h5, perceptronFreeEnergy_half_mul_sq_eq hb]
  refine (hmp.lintegral_comp ((hFm.sub_const _).pow_const 4).ennreal_ofReal).trans_le
    (h4.trans (ENNReal.ofReal_le_ofReal ?_))
  simp only [mul_pow _ (‖_‖ ^ 2), integral_const_mul]
  rw [Fintype.card_fin, Fintype.card_fin] at h2
  have hu : (2 : ℝ) ^ 2 + (1 + 2 * ((N : ℝ) + m)) ^ 2 ≤ 8 * (1 + N + m) ^ 2 := by
    have hN := N.cast_nonneg (α := ℝ)
    have hm := m.cast_nonneg (α := ℝ)
    nlinarith [mul_nonneg hN hm]
  calc (11 * 4 ^ 2) ^ 2 * ((4 * R ^ 2 * b ^ 2) ^ 2 * _)
      ≤ (11 * 4 ^ 2) ^ 2 * ((4 * R ^ 2 * b ^ 2) ^ 2 *
          ((64 * R ^ 2) ^ 2 * (2 ^ 2 * (8 * (1 + N + m) ^ 2)))) := by
        gcongr
        refine h2.trans ?_
        gcongr
    _ = (176 ^ 2 * 2 ^ 21) * (b ^ 4 * R ^ 8 * (1 + N + m) ^ 2) := by ring
    _ ≤ 2 ^ 36 * (b ^ 4 * R ^ 8 * (1 + N + m) ^ 2) := by gcongr; norm_num
    _ = _ := by ring

/-- **Convergence of the free energy of the Hopfield model with bounded entries.** Under the
assumptions of `tendsto_integral_perceptronFreeEnergy_half_mul_sq_of_abs_le`, the free energy per
spin converges to `P` in `L¹`, and not only in mean. -/
theorem tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_sub_of_abs_le {α : ℝ} {M : ℕ → ℕ}
    (hb : 0 ≤ b) {P : ℝ}
    (hP : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + b / 2 * (s : ℝ) ^ 2)) atTop (𝓝 P)) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {R : ℝ} {μ : ∀ N, ℕ → Fin N → Measure ℝ}
    [∀ N a i, IsProbabilityMeasure (μ N a i)] (h0 : ∀ N a i, ∫ y, y ∂μ N a i = 0)
    (h1 : ∀ N a i, ∫ y, y ^ 2 ∂μ N a i = 1) (hR : ∀ N a i, ∀ᵐ y ∂μ N a i, |y| ≤ R)
    (hs : ∀ N i, ∀ᵐ y ∂μ N 0 i, |y| = 1) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x - P|
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi fun i : Fin N => μ N a i)) atTop (𝓝 0) := by
  obtain ⟨r, hrR, hr0⟩ : ∃ r, R ≤ r ∧ 0 < r := ⟨max R 1, le_max_left _ _, by positivity⟩
  have hv (N : ℕ) := memLp_and_variance_perceptronFreeEnergy_half_mul_sq_le (m := M N)
    (ρ := fun a i => μ N a i) hb hr0 (fun a i => h0 N a i)
    fun a i => (hR N a i).mono fun y hy => hy.trans hrR
  have hlim : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ ^ 2 * (1024 * b ^ 2 * r ^ 4 * (1 + N + M N)))
      atTop (𝓝 0) := by
    have h2 := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h := (((h2.pow 2).add h2).add (h2.mul hM)).const_mul (1024 * b ^ 2 * r ^ 4)
    simp only [zero_pow two_ne_zero, zero_mul, add_zero, mul_zero] at h
    refine h.congr' ((eventually_ne_atTop 0).mono fun N hN => ?_)
    have hN1 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    field_simp
  exact tendsto_integral_abs_of_tendsto_integral_sq
    (.of_forall fun N => ((hv N).1.const_mul _).sub (memLp_const P))
    (tendsto_integral_sq_mul_sub_of_variance_le (.of_forall hv)
      (tendsto_integral_perceptronFreeEnergy_half_mul_sq_of_abs_le hb hP hα hM h0 h1 hR hs) hlim)

/-- **Almost sure convergence of the free energy of the Hopfield model with bounded entries.** Let
the patterns for all `N` be random variables on one probability space, with the laws in
`tendsto_integral_perceptronFreeEnergy_half_mul_sq_of_abs_le`. The joint law for different `N` is
arbitrary. Then the free energy per spin converges to `P` almost surely. -/
theorem ae_tendsto_perceptronFreeEnergy_half_mul_sq_of_abs_le {α : ℝ} {M : ℕ → ℕ}
    (hb : 0 ≤ b) {P : ℝ}
    (hP : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + b / 2 * (s : ℝ) ^ 2)) atTop (𝓝 P)) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {R : ℝ} {μ : ∀ N, ℕ → Fin N → Measure ℝ}
    [∀ N a i, IsProbabilityMeasure (μ N a i)] (h0 : ∀ N a i, ∫ y, y ∂μ N a i = 0)
    (h1 : ∀ N a i, ∫ y, y ^ 2 ∂μ N a i = 1) (hR : ∀ N a i, ∀ᵐ y ∂μ N a i, |y| ≤ R)
    (hs : ∀ N i, ∀ᵐ y ∂μ N 0 i, |y| = 1) {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {X : ∀ N, Ω → Fin (M N) → Fin N → ℝ}
    (hX : ∀ N, HasLaw (X N) (Measure.pi fun a : Fin (M N) => Measure.pi fun i => μ N a i) ν) :
    ∀ᵐ ω ∂ν, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2)
      (X N ω)) atTop (𝓝 P) := by
  obtain ⟨r, hrR, hr0⟩ : ∃ r, R ≤ r ∧ 0 < r := ⟨max R 1, le_max_left _ _, by positivity⟩
  let F (N : ℕ) : (Fin (M N) → Fin N → ℝ) → ℝ := perceptronFreeEnergy fun y => b / 2 * y ^ 2
  let e (N : ℕ) : ℝ := ∫ x, F N x ∂Measure.pi fun a : Fin (M N) => Measure.pi fun i => μ N a i
  have hFm (N : ℕ) : Measurable (F N) := measurable_perceptronFreeEnergy (by fun_prop)
  have hsum : Summable fun N : ℕ => (N : ℝ)⁻¹ ^ 4 * (1 + N + M N) ^ 2 := by
    have h2 := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h := (((h2.add_const 1).add hM).pow 2).isBigO_one ℝ
    refine summable_of_isBigO_nat (Real.summable_nat_pow_inv.2 one_lt_two)
      (((Asymptotics.isBigO_refl (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) atTop).mul h).congr' ?_ ?_)
    · filter_upwards [eventually_ne_atTop 0] with N hN
      have hN1 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
      field_simp
    · exact .of_forall fun N => mul_one _
  have hfour (N : ℕ) : ∫⁻ ω, ‖(N : ℝ)⁻¹ * (F N (X N ω) - e N)‖ₑ ^ (4 : ℝ) ∂ν ≤
      ENNReal.ofReal (2 ^ 36 * b ^ 4 * r ^ 8 * ((N : ℝ)⁻¹ ^ 4 * (1 + N + M N) ^ 2)) := by
    have h := lintegral_perceptronFreeEnergy_half_mul_sq_sub_integral_pow_four_le (m := M N)
      (ρ := fun a i => μ N a i) hb hr0 (fun a i => h0 N a i)
      fun a i => (hR N a i).mono fun y hy => hy.trans hrR
    rw [← (hX N).lintegral_comp
      (((hFm N).sub_const _).pow_const 4).ennreal_ofReal.aemeasurable] at h
    have hN : (0 : ℝ) ≤ (N : ℝ)⁻¹ ^ 4 := by positivity
    simp only [ENNReal.rpow_ofNat, Real.eNorm_pow_of_even (show Even 4 by decide), mul_pow _ _ 4,
      ENNReal.ofReal_mul hN]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl h).trans_eq ?_
    rw [← ENNReal.ofReal_mul hN, mul_left_comm]
  have hzero := ae_tendsto_zero_of_lintegral_eNorm_rpow_le
    (fun N => (((hFm N).comp_aemeasurable (hX N).aemeasurable).sub_const _).const_mul _ |>.eNorm)
    four_pos (hsum.mul_left _) (.of_forall hfour)
  have hmean := tendsto_integral_perceptronFreeEnergy_half_mul_sq_of_abs_le hb hP hα hM h0 h1 hR hs
  filter_upwards [hzero] with ω hω
  have h := hω.add hmean
  rw [zero_add] at h
  have key (a u v : ℝ) : a * (u - v) + a * v = a * u := by ring
  exact h.congr fun N => key _ _ _

/-- **The free energy of the Hopfield model with random signs, at every temperature and load**
(Ali, Boursier, Chen, Ho, Issa and Mourrat, Corollary 1.5). Let `b > 0` and `α > 0`. The free energy
per spin of the Hopfield model with Gaussian patterns in the uniform field `h` has a limit `Q h`.
For patterns of independent random signs without a field, the free energy per spin converges in
`L¹`, and therefore in mean, to the supremum of `Q h - h² / (2 b)` over `h ∈ [-b, b]`. It also
converges almost surely if the patterns for all `N` are defined on one probability space. -/
theorem exists_tendsto_integral_rademacher_isLUB.{u} (hb : 0 < b) {α : ℝ} (hα : 0 < α) :
    ∃ (Q : ℝ → ℝ) (P : ℝ), IsLUB ((fun h => Q h - h ^ 2 / (2 * b)) '' Icc (-b) b) P ∧
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        (∀ h : ℝ, Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ *
          ∑ σ : Fin N → ℤˣ, Real.exp (h * ∑ i, ((σ i : ℤ) : ℝ) +
            ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)) - Q h| ∂patternLaw[M N, N]) atTop (𝓝 0)) ∧
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x - P|
          ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => rademacherMeasure))
          atTop (𝓝 0) ∧
        ∀ {Ω : Type u} [MeasurableSpace Ω] {ν : Measure Ω} {X : ∀ N, Ω → Fin (M N) → Fin N → ℝ},
          (∀ N, HasLaw (X N) (Measure.pi fun _ => Measure.pi fun _ => rademacherMeasure) ν) →
          ∀ᵐ ω ∂ν, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
            perceptronFreeEnergy (fun y => b / 2 * y ^ 2) (X N ω)) atTop (𝓝 P) := by
  choose Q hQ hlim using fun h : ℝ =>
    exists_tendsto_integral_abs_log_sum_exp_add_uniform_field_half_mul_sq_sub b h hα
  obtain ⟨P, hP, -⟩ := exists_tendsto_integral_abs_log_sum_exp_add_overlap_half_mul_sq_sub
    (e := fun s => b / 2 * s ^ 2) b hα (by fun_prop)
  obtain ⟨-, h2, h3⟩ := moments_rademacherMeasure
  have hs : ∀ᵐ y ∂rademacherMeasure, |y| = 1 :=
    ae_eq_one_or_eq_neg_one_rademacherMeasure.mono fun _ hy => (abs_eq zero_le_one).2 hy
  refine ⟨Q, P, isLUB_image_sub_sq_div_iSup_teacherParisiValue hb hα.le hP hQ, fun M hM =>
    ⟨fun h => hlim h M hM, ?_, fun hX => ?_⟩⟩
  · exact tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_sub_of_abs_le hb.le hP hα hM
      (μ := fun _ _ _ => rademacherMeasure) (fun _ _ _ => h2) (fun _ _ _ => h3)
      (fun _ _ _ => hs.mono fun _ hy => hy.le) fun _ _ => hs
  · exact ae_tendsto_perceptronFreeEnergy_half_mul_sq_of_abs_le hb.le hP hα hM
      (μ := fun _ _ _ => rademacherMeasure) (fun _ _ _ => h2) (fun _ _ _ => h3)
      (fun _ _ _ => hs.mono fun _ hy => hy.le) (fun _ _ => hs) hX

end SpinGlasses
