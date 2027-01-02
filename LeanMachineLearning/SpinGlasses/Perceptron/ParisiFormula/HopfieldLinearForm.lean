/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import LeanMachineLearning.ForMathlib.Algebra.Order.BigOperators.SumSq
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumLimit
import LeanMachineLearning.ForMathlib.Data.Finset.FunctionImage
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AverageLipschitz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.BoundedMoments
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Order.Interval.UnitIoo
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.SquareLinearizationBall
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LinearEnergyRetainedEntries
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LinearEnergyUniversality
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.MatrixNormMoment
import LeanMachineLearning.ForMathlib.Topology.Order.TendstoAtTopOfRatio
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticTruncation
import TauCeti.MeasureTheory.Function.Lp.Pi

/-!
# The linear form of the Hopfield energy

The Hopfield model with the patterns `xₐ`, `a < m`, has the energy `(b / 2) ∑ₐ (N^{-1/2} σ · xₐ)²`.
A standard Gaussian vector `z` makes it linear in the entries of the patterns: the partition
function is the average of `exp (√(b / N) ∑ₐ zₐ (σ · xₐ))` over `σ` and `z`. If `z` is restricted to
a bounded set `D`, then the coefficients of the entries are bounded, and the entries with small
coefficients can be replaced by Gaussian variables.

This file has the estimates for a general set `D`. They are used in
`HopfieldBoundedPatternLimit.lean` for a cover of a ball, and in `HopfieldRetrieval.lean` for the
vectors with small coordinates.

## Main results

* `SpinGlasses.HopfieldLinear.integral_exp_sum_mul_coef_eq`: the linear form for a set `D`.
* `SpinGlasses.HopfieldLinear.log_integral_exp_sum_piecewise_mul_coef_le`: the upper bound by the
  squares of the fields.
* `SpinGlasses.HopfieldLinear.log_inv_two_pow_mul_sum_exp_le`: the bound of the squares by a cover.
* `SpinGlasses.HopfieldLinear.integral_log_sum_linear_le`: the replacement of the entries with
  small coefficients by Gaussian variables.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses, Volume I*, 2011], Chapter 4, for the Gaussian
  linearization of the Hopfield model. The restriction to sets is not in this source.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set TauCeti.Probability
open scoped Matrix NNReal RealInnerProductSpace Matrix.Norms.L2Operator

namespace SpinGlasses.HopfieldLinear

open scoped IsingPerturbation

variable {b c T : ℝ} {N m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}

/-- The coefficient of the entry `k = (a, i)` at the configuration `p = (σ, z)`: it is
`√(b / N) z a σ i` for `z ∈ D` and `0` otherwise. -/
scoped notation "coef[" b ", " N ", " D "]" => fun (k : Fin _ × Fin N)
  (p : (Fin N → ℤˣ) × EuclideanSpace ℝ (Fin _)) =>
    Set.indicator D (fun z => √b * (√((N : ℕ) : ℝ))⁻¹ * z (Prod.fst k)) (Prod.snd p) *
      ((Prod.fst p (Prod.snd k) : ℤ) : ℝ)

/-- The law of the pair `(σ, z)`: uniform signs and an independent standard Gaussian vector. -/
scoped notation "signGaussian[" N ", " m "]" =>
  Measure.prod (uniformOn (univ : Set (Fin N → ℤˣ))) (stdGaussian (EuclideanSpace ℝ (Fin m)))

theorem sum_mul_coef (x : Fin m × Fin N → ℝ) (σ : Fin N → ℤˣ)
    (z : EuclideanSpace ℝ (Fin m)) :
    ∑ k, x k * coef[b, N, D] k (σ, z) = D.indicator (fun z => ⟪z, WithLp.toLp 2 fun a =>
      √b * patternField[N, σ, fun i => x (a, i)]⟫) z := by
  by_cases hz : z ∈ D
  · simp only [indicator_of_mem hz, Fintype.sum_prod_type, PiLp.inner_apply, dotProduct,
      Finset.mul_sum, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
  · simp [indicator_of_notMem hz]

theorem half_norm_sq_toLp (hb : 0 ≤ b) (x : Fin m → Fin N → ℝ) (σ : Fin N → ℤˣ) :
    ‖(WithLp.toLp 2 fun a => √b * patternField[N, σ, x a] : EuclideanSpace ℝ (Fin m))‖ ^ 2 / 2 =
      ∑ a, b / 2 * patternField[N, σ, x a] ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt hb, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem sum_sq_coef_le (hb : 0 ≤ b) (hT : 0 ≤ T) (hD : ∀ z ∈ D, ‖z‖ ^ 2 ≤ T)
    (p : (Fin N → ℤˣ) × EuclideanSpace ℝ (Fin m)) :
    ∑ k, coef[b, N, D] k p ^ 2 ≤ b * T := by
  by_cases hz : p.2 ∈ D
  · simp only [indicator_of_mem hz, mul_pow, Int.cast_units_sq, mul_one, Fintype.sum_prod_type,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt hb, Real.sq_sqrt N.cast_nonneg]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    calc (N : ℝ) * (b * (N : ℝ)⁻¹ * ‖p.2‖ ^ 2) = N * (N : ℝ)⁻¹ * (b * ‖p.2‖ ^ 2) := by ring
      _ ≤ 1 * (b * T) := mul_le_mul mul_inv_le_one (mul_le_mul_of_nonneg_left (hD _ hz) hb)
          (by positivity) zero_le_one
      _ = b * T := one_mul _
  · simpa [indicator_of_notMem hz] using mul_nonneg hb hT

theorem measurable_coef (hD : MeasurableSet D) (k : Fin m × Fin N) :
    Measurable (coef[b, N, D] k) := by
  have h : Measurable (D.indicator fun z : EuclideanSpace ℝ (Fin m) =>
    √b * (√((N : ℕ) : ℝ))⁻¹ * z k.1) := Measurable.indicator (by fun_prop) hD
  exact (h.comp measurable_snd).mul (by fun_prop)

theorem abs_coef_le (hb : 0 ≤ b) (hT : 0 ≤ T) (hD : ∀ z ∈ D, ‖z‖ ^ 2 ≤ T)
    (k : Fin m × Fin N) (p : (Fin N → ℤˣ) × EuclideanSpace ℝ (Fin m)) :
    |coef[b, N, D] k p| ≤ √(b * T) :=
  Real.abs_le_sqrt ((Finset.single_le_sum (fun j _ => sq_nonneg (coef[b, N, D] j p))
    (Finset.mem_univ k)).trans (sum_sq_coef_le hb hT hD p))

theorem integrable_exp_sum_mul_coef (hb : 0 ≤ b) (hT : 0 ≤ T) (hDm : MeasurableSet D)
    (hD : ∀ z ∈ D, ‖z‖ ^ 2 ≤ T) (x : Fin m × Fin N → ℝ) :
    Integrable (fun p => Real.exp (∑ k, x k * coef[b, N, D] k p)) signGaussian[N, m] := by
  have hm := measurable_coef (b := b) (N := N) hDm
  refine integrable_exp_of_ae_le (C := ∑ k, |x k| * √(b * T)) (by fun_prop)
    (ae_of_all _ fun p => Finset.sum_le_sum fun k _ => (le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_coef_le hb hT hD k p) (abs_nonneg _)

theorem one_le_integral_exp_sum_mul_coef (hb : 0 ≤ b) (hT : 0 ≤ T) (hDm : MeasurableSet D)
    (hD : ∀ z ∈ D, ‖z‖ ^ 2 ≤ T) (x : Fin m × Fin N → ℝ) :
    1 ≤ ∫ p, Real.exp (∑ k, x k * coef[b, N, D] k p) ∂signGaussian[N, m] := by
  have hi := integrable_exp_sum_mul_coef hb hT hDm hD x
  have hm := measurable_coef (b := b) (N := N) hDm
  have hc (k : Fin m × Fin N) : Integrable (coef[b, N, D] k) signGaussian[N, m] :=
    .of_bound (hm k).aestronglyMeasurable (√(b * T)) (ae_of_all _ (abs_coef_le hb hT hD k))
  have h0 (k : Fin m × Fin N) : ∫ p, coef[b, N, D] k p ∂signGaussian[N, m] = 0 := by
    have h1 : ∫ σ : Fin N → ℤˣ, ((σ k.2 : ℤ) : ℝ) ∂uniformOn univ = 0 := by
      rw [TauCeti.Probability.integral_uniformOn_univ]
      have h := Equiv.sum_comp (Equiv.neg (Fin N → ℤˣ)) fun σ => ((σ k.2 : ℤ) : ℝ)
      simp only [Equiv.neg_apply, Pi.neg_apply, Units.val_neg, Int.cast_neg,
        Finset.sum_neg_distrib] at h
      rw [self_eq_neg.1 h.symm, smul_zero]
    have h2 := integral_prod_mul (μ := uniformOn (univ : Set (Fin N → ℤˣ)))
      (ν := stdGaussian (EuclideanSpace ℝ (Fin m))) (fun σ => ((σ k.2 : ℤ) : ℝ))
      (D.indicator fun z => √b * (√((N : ℕ) : ℝ))⁻¹ * z k.1)
    rw [h1, zero_mul] at h2
    rw [← h2]
    exact integral_congr_ae (.of_forall fun p => mul_comm _ _)
  have h1 : ∫ p, (∑ k, x k * coef[b, N, D] k p + 1) ∂signGaussian[N, m] = 1 := by
    rw [integral_add (integrable_finsetSum _ fun k _ => (hc k).const_mul _) (integrable_const _),
      integral_finsetSum _ fun k _ => (hc k).const_mul _]
    simp only [integral_const_mul, h0]
    simp
  rw [← h1]
  exact integral_mono ((integrable_finsetSum _ fun k _ => (hc k).const_mul _).add
    (integrable_const _)) hi fun p => Real.add_one_le_exp _

theorem integral_exp_inner_eq (hb : 0 ≤ b) (x : Fin m → Fin N → ℝ) (σ : Fin N → ℤˣ) :
    ∫ z, Real.exp ⟪z, WithLp.toLp 2 fun a => √b * patternField[N, σ, x a]⟫
      ∂stdGaussian (EuclideanSpace ℝ (Fin m)) =
      Real.exp (∑ a, b / 2 * patternField[N, σ, x a] ^ 2) := by
  rw [← half_norm_sq_toLp hb, ← integral_exp_inner_stdGaussian]
  exact integral_congr_ae (.of_forall fun z => congrArg _ (real_inner_comm _ _))

/-- For fixed signs, the exponential of the energy is at most `1 + exp ⟪z, u⟫`, where `u` is the
vector of the scaled fields, and it is integrable. -/
theorem integrable_and_integral_exp_indicator_inner_le (hDm : MeasurableSet D)
    (u : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun z => Real.exp (D.indicator (fun z => ⟪z, u⟫) z)) (stdGaussian _) ∧
      ∫ z, Real.exp (D.indicator (fun z => ⟪z, u⟫) z) ∂stdGaussian _ ≤
        1 + Real.exp (‖u‖ ^ 2 / 2) := by
  have h0 : Integrable (fun z => Real.exp ⟪z, u⟫) (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
    (integrable_exp_inner_stdGaussian u).congr
      (.of_forall fun z => congrArg Real.exp (real_inner_comm _ _))
  have h1 (z : EuclideanSpace ℝ (Fin m)) :
      Real.exp (D.indicator (fun z => ⟪z, u⟫) z) ≤ 1 + Real.exp ⟪z, u⟫ := by
    by_cases hz : z ∈ D
    · simp [indicator_of_mem hz]
    · simp [indicator_of_notMem hz, (Real.exp_pos _).le]
  have hi := (integrable_const (μ := stdGaussian (EuclideanSpace ℝ (Fin m))) (1 : ℝ)).fun_add h0
  have h2 : Measurable (D.indicator fun z : EuclideanSpace ℝ (Fin m) => ⟪z, u⟫) :=
    Measurable.indicator (by fun_prop) hDm
  have h3 : Integrable (fun z => Real.exp (D.indicator (fun z => ⟪z, u⟫) z)) (stdGaussian _) :=
    hi.mono' h2.exp.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact h1 z)
  refine ⟨h3, (integral_mono h3 hi h1).trans_eq ?_⟩
  rw [integral_add (integrable_const _) h0, ← integral_exp_inner_stdGaussian]
  simp only [integral_const, probReal_univ, one_smul]
  exact congrArg _ (integral_congr_ae (.of_forall fun z =>
    congrArg Real.exp (real_inner_comm _ _)))

/-- The partition function of the linear energy as an average over the signs. -/
theorem integral_exp_sum_mul_coef_eq (hb : 0 ≤ b) (hT : 0 ≤ T) (hDm : MeasurableSet D)
    (hD : ∀ z ∈ D, ‖z‖ ^ 2 ≤ T) (x : Fin m × Fin N → ℝ) :
    ∫ p, Real.exp (∑ k, x k * coef[b, N, D] k p) ∂signGaussian[N, m] =
      (2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, ∫ z, Real.exp (D.indicator (fun z => ⟪z, WithLp.toLp 2 fun a =>
        √b * patternField[N, σ, fun i => x (a, i)]⟫) z) ∂stdGaussian _ := by
  rw [integral_prod _ (integrable_exp_sum_mul_coef hb hT hDm hD x),
    TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]
  simp only [sum_mul_coef]
  simp

/-- The partition function of the linear energy is at most `1` plus the one of the squares. -/
theorem integral_exp_sum_mul_coef_le (hb : 0 ≤ b) (hT : 0 ≤ T) (hDm : MeasurableSet D)
    (hD : ∀ z ∈ D, ‖z‖ ^ 2 ≤ T) (x : Fin m × Fin N → ℝ) :
    ∫ p, Real.exp (∑ k, x k * coef[b, N, D] k p) ∂signGaussian[N, m] ≤
      1 + (2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ a, b / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2) := by
  rw [integral_exp_sum_mul_coef_eq hb hT hDm hD]
  have h := Finset.sum_le_sum fun (σ : Fin N → ℤˣ) (_ : σ ∈ Finset.univ) =>
    (integrable_and_integral_exp_indicator_inner_le hDm (WithLp.toLp 2 fun a =>
      √b * patternField[N, σ, fun i => x (a, i)])).2
  simp only [half_norm_sq_toLp hb _ _] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [Finset.sum_add_distrib, mul_add]
  simp

/-- **Linearization with a cover of the ball.** Let the sets `D j` cover the ball `‖z‖² ≤ T`. If
`4 (m + b ∑ₐ yₐ²) ≤ T` for the fields `yₐ` of every configuration, then the partition function of
the squares is at most twice the sum of the partition functions of the linear energies on the sets
`D j`. -/
theorem inv_two_pow_mul_sum_exp_le_two_mul_sum_integral (hb : 0 ≤ b) {J : Type*} [Fintype J]
    {D : J → Set (EuclideanSpace ℝ (Fin m))} (hDm : ∀ j, MeasurableSet (D j))
    (hD : ∀ j, ∀ z ∈ D j, ‖z‖ ^ 2 ≤ T) (hcov : ∀ z, ‖z‖ ^ 2 ≤ T → ∃ j, z ∈ D j)
    (x : Fin m × Fin N → ℝ) (hx : ∀ σ : Fin N → ℤˣ,
      4 * (m + b * ∑ a, patternField[N, σ, fun i => x (a, i)] ^ 2) ≤ T) :
    (2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ a, b / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2) ≤
      2 * ∑ j, ∫ p, Real.exp (∑ k, x k * coef[b, N, D j] k p) ∂signGaussian[N, m] := by
  have hT : 0 ≤ T := le_trans (by positivity) (hx 1)
  simp only [integral_exp_sum_mul_coef_eq hb hT (hDm _) (hD _)]
  rw [← Finset.mul_sum, mul_left_comm, Finset.sum_comm, Finset.mul_sum (a := (2 : ℝ))]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (by positivity)
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin m),
      u = WithLp.toLp 2 fun a => √b * patternField[N, σ, fun i => x (a, i)] := ⟨_, rfl⟩
  have hi (j : J) := (integrable_and_integral_exp_indicator_inner_le (hDm j) u).1
  have hn := half_norm_sq_toLp hb (fun a i => x (a, i)) σ
  rw [← hu] at hn
  have h4 : 4 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) + ‖u‖ ^ 2) ≤ T := by
    refine le_trans (le_of_eq ?_) (hx σ)
    have h5 : ‖u‖ ^ 2 = 2 * ∑ a, b / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2 := by
      linarith
    rw [h5, finrank_euclideanSpace, Fintype.card_fin, ← Finset.mul_sum]
    ring
  rw [← hn, ← hu, ← integral_finsetSum _ fun j _ => hi j]
  refine (exp_half_norm_sq_le_two_mul_integral_indicator u h4).trans
    (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ fun z =>
      indicator_nonneg (fun _ _ => (Real.exp_pos _).le) z) (integrable_finsetSum _ fun j _ => hi j)
      (ae_of_all _ fun z => ?_)) zero_le_two)
  have h0 (j : J) : 0 ≤ Real.exp ((D j).indicator (fun z => ⟪z, u⟫) z) := (Real.exp_pos _).le
  by_cases hz : z ∈ {z : EuclideanSpace ℝ (Fin m) | ‖z‖ ^ 2 ≤ T}
  · obtain ⟨j, hj⟩ := hcov z hz
    rw [indicator_of_mem hz]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ j))
    rw [indicator_of_mem hj]
  · rw [indicator_of_notMem hz]
    exact Finset.sum_nonneg fun j _ => h0 j

/-! ### The cover of the ball by sets with few large coordinates -/

/-- A vector with `‖z‖² ≤ (k + 1) r²` has at most `k` coordinates larger than `r`. -/
theorem exists_forall_notMem_image_abs_le [Nonempty (Fin m)] {k : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {z : EuclideanSpace ℝ (Fin m)} (hz : ‖z‖ ^ 2 ≤ (k + 1) * r ^ 2) :
    ∃ j : Fin k → Fin m, ∀ a ∉ Finset.univ.image j, |z a| ≤ r := by
  obtain ⟨j, hj⟩ := Finset.exists_subset_image_univ (κ := Fin k) _ ((Finset.card_filter_lt_abs_le
    (s := Finset.univ) (x := z) hr (by rwa [← EuclideanSpace.real_norm_sq_eq])).trans_eq
      (Fintype.card_fin k).symm)
  exact ⟨j, fun a ha => not_lt.1 fun h => ha (hj (by simpa using h))⟩

theorem measurableSet_ballOutside (T r : ℝ) (S : Finset (Fin m)) :
    MeasurableSet {z : EuclideanSpace ℝ (Fin m) | ‖z‖ ^ 2 ≤ T ∧ ∀ a ∉ S, |z a| ≤ r} :=
  have h0 : MeasurableSet {z : EuclideanSpace ℝ (Fin m) | ‖z‖ ^ 2 ≤ T} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  h0.inter (by
    have h : {z : EuclideanSpace ℝ (Fin m) | ∀ a ∉ S, |z a| ≤ r} =
        ⋂ a ∈ (Sᶜ : Finset (Fin m)), {z | |z a| ≤ r} := by ext; simp
    exact h ▸ Finset.measurableSet_biInter _ fun a _ =>
      measurableSet_le (by fun_prop) (by fun_prop))

/-- The coefficients of the entries outside the patterns in `S` are small. -/
theorem abs_coef_ballOutside_le (hN : N ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) (S : Finset (Fin m))
    {k : Fin m × Fin N} (hk : k.1 ∉ S) (p : (Fin N → ℤˣ) × EuclideanSpace ℝ (Fin m)) :
    |coef[b, N, {z | ‖z‖ ^ 2 ≤ T ∧ ∀ a ∉ S, |z a| ≤ δ * √N}] k p| ≤ √b * δ := by
  have hN1 : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))
  rw [abs_mul, abs_unit_intCast, mul_one]
  by_cases hp : p.2 ∈ {z : EuclideanSpace ℝ (Fin m) | ‖z‖ ^ 2 ≤ T ∧ ∀ a ∉ S, |z a| ≤ δ * √N}
  · rw [indicator_of_mem hp, abs_mul, abs_of_nonneg (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact (inv_mul_le_iff₀ hN1).2 ((hp.2 _ hk).trans_eq (mul_comm _ _))
  · rw [indicator_of_notMem hp, abs_zero]
    positivity

/-- The free energy of the linear energy, with the patterns `x a` for `a ∈ S` and `g a` for
`a ∉ S`, is at most the one of the squares of the fields of all these patterns, plus `log 2`. -/
theorem log_integral_exp_sum_piecewise_mul_coef_le (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hDm : MeasurableSet D) (hD : ∀ z ∈ D, ‖z‖ ^ 2 ≤ T) (S : Finset (Fin m))
    (x g : Fin m × Fin N → ℝ) :
    Real.log (∫ p, Real.exp (∑ k, {k : Fin m × Fin N | k.1 ∈ S}.piecewise x g k *
        coef[b, N, D] k p) ∂signGaussian[N, m]) ≤
      Real.log 2 + Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
        ∑ a ∈ S, b / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2 +
          ∑ a, b / 2 * patternField[N, σ, fun i => g (a, i)] ^ 2)) := by
  set W := (2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
    ∑ a ∈ S, b / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2 +
      ∑ a, b / 2 * patternField[N, σ, fun i => g (a, i)] ^ 2) with hW
  have h1 : 1 ≤ W :=
    Finset.one_le_inv_mul_sum_exp (by positivity) (by simp) fun σ _ => by positivity
  have h2 := integral_exp_sum_mul_coef_le hb hT hDm hD
    ({k : Fin m × Fin N | k.1 ∈ S}.piecewise x g)
  have h3 : (2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (∑ a, b / 2 * patternField[N, σ, fun i =>
      {k : Fin m × Fin N | k.1 ∈ S}.piecewise x g (a, i)] ^ 2) ≤ W := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => Real.exp_le_exp.2 ?_)
      (by positivity)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun a ha => ?_
      simp [Set.piecewise, ha]
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun a ha => ?_))
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun a _ _ => by positivity)
      simp [Set.piecewise, (Finset.mem_filter.1 ha).2]
  rw [← Real.log_mul two_ne_zero (by linarith)]
  refine Real.log_le_log (zero_lt_one.trans_le
    (one_le_integral_exp_sum_mul_coef hb hT hDm hD _)) ?_
  linarith

/-! ### The bound for a finite number of spins -/

/-- The logarithm of the average exponential of the squares of the fields of two families of
patterns is integrable if the entries have second moments. -/
theorem integrable_log_sum_exp_two_families {μ ν : Fin m × Fin N → Measure ℝ}
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)]
    (hμ : ∀ k, MemLp id 2 (μ k)) (hν : ∀ k, MemLp id 2 (ν k)) (b c : ℝ) (S : Finset (Fin m)) :
    Integrable (fun z : (Fin m × Fin N → ℝ) × (Fin m × Fin N → ℝ) =>
      Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
        ∑ a ∈ S, c / 2 * patternField[N, σ, fun i => z.1 (a, i)] ^ 2 +
          ∑ a, b / 2 * patternField[N, σ, fun i => z.2 (a, i)] ^ 2)))
      ((Measure.pi μ).prod (Measure.pi ν)) := by
  have h (κ : Fin m × Fin N → Measure ℝ) [∀ k, IsProbabilityMeasure (κ k)]
      (hκ : ∀ k, MemLp id 2 (κ k)) (b : ℝ) (σ : Fin N → ℤˣ) (a : Fin m) :
      Integrable (fun x : Fin m × Fin N → ℝ =>
        b / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2) (Measure.pi κ) := by
    have h1 : MemLp (fun x : Fin m × Fin N → ℝ => patternField[N, σ, fun i => x (a, i)]) 2
        (Measure.pi κ) := memLp_finsetSum _ fun i _ =>
      MemLp.const_mul (f := fun x : Fin m × Fin N → ℝ => x (a, i))
        (TauCeti.memLp_comp_eval κ (fun _ _ => inferInstance) (hκ (a, i))) _
    exact h1.integrable_sq.const_mul _
  simp only [log_inv_two_pow_mul_sum_exp]
  refine integrable_log_sum_exp fun σ => (integrable_const _).add (Integrable.add ?_ ?_)
  · exact integrable_finsetSum _ fun a _ => (h μ hμ c σ a).comp_fst _
  · exact integrable_finsetSum _ fun a _ => (h ν hν b σ a).comp_snd _

/-- The logarithm of the partition function of the squares: a bound by the linear energies on the
cover, with an error for the patterns with a large operator norm. -/
theorem log_inv_two_pow_mul_sum_exp_le (hb : 0 ≤ b) {J : Type*} [Fintype J] [Nonempty J]
    {D : J → Set (EuclideanSpace ℝ (Fin m))} (hDm : ∀ j, MeasurableSet (D j)) {Q : ℝ} (hQ : 0 < Q)
    (hT : 4 * (m + b * Q) ≤ T)
    (hD : ∀ j, ∀ z ∈ D j, ‖z‖ ^ 2 ≤ T) (hcov : ∀ z, ‖z‖ ^ 2 ≤ T → ∃ j, z ∈ D j)
    (x : Fin m × Fin N → ℝ) {V : ℝ}
    (hV : ∀ σ : Fin N → ℤˣ, ∑ a, patternField[N, σ, fun i => x (a, i)] ^ 2 ≤ V) :
    Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ a, b / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2)) ≤
      Real.log 2 + Real.log (∑ j, ∫ p, Real.exp (∑ k, x k * coef[b, N, D j] k p)
        ∂signGaussian[N, m]) + b / (2 * Q) * V ^ 2 := by
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  have hV0 : 0 ≤ V := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hV 1)
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have h1 : 1 ≤ ∑ j, ∫ p, Real.exp (∑ k, x k * coef[b, N, D j] k p) ∂signGaussian[N, m] :=
    (one_le_integral_exp_sum_mul_coef hb hT0 (hDm j₀) (hD j₀) x).trans (Finset.single_le_sum
      (f := fun j => ∫ p, Real.exp (∑ k, x k * coef[b, N, D j] k p) ∂signGaussian[N, m])
      (fun j _ => integral_nonneg fun _ => (Real.exp_pos _).le) (Finset.mem_univ j₀))
  have hZ : 0 < (2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
      Real.exp (∑ a, b / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2) := by positivity
  rcases le_total V Q with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← Real.log_mul two_ne_zero (by linarith)]
    refine Real.log_le_log hZ (inv_two_pow_mul_sum_exp_le_two_mul_sum_integral hb hDm hD hcov x
      fun σ => le_trans ?_ hT)
    gcongr
    exact (hV σ).trans h
  · refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (Real.log_nonneg one_le_two)
      (Real.log_nonneg h1)))
    have h2 : b / 2 * V ≤ b / (2 * Q) * V ^ 2 := by
      calc b / 2 * V = b / (2 * Q) * (Q * V) := by field_simp
        _ ≤ b / (2 * Q) * (V * V) := by gcongr
        _ = _ := by rw [sq]
    refine le_trans ((Real.log_le_iff_le_exp hZ).2 ?_) h2
    rw [inv_mul_le_iff₀ (by positivity)]
    refine (Finset.sum_le_card_nsmul _ _ (Real.exp (b / 2 * V)) fun σ _ =>
      Real.exp_le_exp.2 ?_).trans_eq (by simp)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hV σ) (by positivity)

/-- `|y| ^ 3 exp (2 c |y|)` is integrable for the standard Gaussian law. -/
theorem integrable_abs_pow_three_mul_exp_gaussianReal {c : ℝ}
    (hc : 0 ≤ 2 * c) :
    Integrable (fun y => |y| ^ 3 * Real.exp (2 * c * |y|)) (gaussianReal 0 1) :=
  have h (t : ℝ) : Integrable (fun y => Real.exp (t * y)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal t
  have h1 := integrable_pow_abs_mul_exp_add_of_integrable_exp_mul (X := fun y : ℝ => y) (v := 0)
    (h (0 + (2 * c + 1))) (h (0 - (2 * c + 1))) hc (by rw [abs_of_nonneg] <;> linarith) 3
  by simpa using h1

/-- For the standard Gaussian law, the mean of `|y| ^ 3 exp (2 c |y|)` is nondecreasing in
`c ≥ 0`. -/
theorem integral_abs_pow_three_mul_exp_mono {c c' : ℝ} (hc : 0 ≤ c) (h : c ≤ c') :
    ∫ y, |y| ^ 3 * Real.exp (2 * c * |y|) ∂gaussianReal 0 1 ≤
      ∫ y, |y| ^ 3 * Real.exp (2 * c' * |y|) ∂gaussianReal 0 1 := by
  have hc' := hc.trans h
  refine integral_mono (integrable_abs_pow_three_mul_exp_gaussianReal (by positivity))
    (integrable_abs_pow_three_mul_exp_gaussianReal (by positivity)) fun y => ?_
  beta_reduce
  gcongr

/-- Row weights `r` with `b r² ≤ c` change the squares of the coefficients to at most those for
`c`. -/
private theorem sq_mul_coef_le (hb : 0 ≤ b) (hc : 0 ≤ c) {r : ℝ} (hr : b * r ^ 2 ≤ c)
    (k : Fin m × Fin N) (p : (Fin N → ℤˣ) × EuclideanSpace ℝ (Fin m)) :
    (r * coef[b, N, D] k p) ^ 2 ≤ coef[c, N, D] k p ^ 2 := by
  by_cases hp : p.2 ∈ D
  · simp only [indicator_of_mem hp, mul_pow, Real.sq_sqrt hb, Real.sq_sqrt hc]
    calc _ = b * r ^ 2 * (((√N)⁻¹ ^ 2 * p.2 k.1 ^ 2) * ((p.1 k.2 : ℤ) : ℝ) ^ 2) := by ring
      _ ≤ c * (((√N)⁻¹ ^ 2 * p.2 k.1 ^ 2) * ((p.1 k.2 : ℤ) : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  · simp [indicator_of_notMem hp]

/-- The mean free energy of the linear energy, with random patterns `w a • x a` for `a ∈ S` and
Gaussian patterns for `a ∉ S`, is at most `log 2` plus the one of the squares of the fields, if the
weights satisfy `b (w a)² ≤ c` and `w a = 1` for `a ∉ S`. -/
theorem integral_integral_log_integral_exp_piecewise_le (hb : 0 ≤ b) (hc : 0 ≤ c) (hT : 0 ≤ T)
    (hDm : MeasurableSet D) (hD : ∀ z ∈ D, ‖z‖ ^ 2 ≤ T) {ρ : Fin m × Fin N → Measure ℝ}
    [∀ k, IsProbabilityMeasure (ρ k)] (hρ : ∀ k, MemLp id 2 (ρ k)) (S : Finset (Fin m))
    {w : Fin m → ℝ} (hw : ∀ a, b * w a ^ 2 ≤ c) (hw1 : ∀ a ∉ S, w a = 1) :
    ∫ x : Fin m × Fin N → ℝ, ∫ g : Fin m × Fin N → ℝ, Real.log (∫ p, Real.exp (
        ∑ k, {k : Fin m × Fin N | k.1 ∈ S}.piecewise x g k * (w k.1 * coef[b, N, D] k p))
          ∂signGaussian[N, m]) ∂(Measure.pi fun _ => gaussianReal 0 1) ∂Measure.pi ρ ≤
      Real.log 2 + ∫ x : Fin m × Fin N → ℝ, ∫ g : Fin m × Fin N → ℝ,
        Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
          ∑ a ∈ S, c / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2 +
            ∑ a, b / 2 * patternField[N, σ, fun i => g (a, i)] ^ 2))
        ∂(Measure.pi fun _ => gaussianReal 0 1) ∂Measure.pi ρ := by
  have hγ : MemLp id 2 (gaussianReal 0 1) := IsGaussian.memLp_id _ 2 (by simp)
  have hF := integrable_log_integral_exp_add_sum_piecewise_mul (η := signGaussian[N, m])
    (w := fun _ => 0) (W := 0) (φ := fun k p => w k.1 * coef[b, N, D] k p) (C := √(c * T))
    (μ := ρ) (ν := fun _ => gaussianReal 0 1) {k : Fin m × Fin N | k.1 ∈ S}
    (fun l => ((hρ l).integrable one_le_two).abs) (fun l => (hγ.integrable one_le_two).abs)
    measurable_const (fun a => by simp) (fun k => (measurable_coef hDm k).const_mul _)
    fun k p => (sq_le_sq.1 (sq_mul_coef_le hb hc (hw k.1) k p)).trans (abs_coef_le hc hT hD k p)
  have hG := integrable_log_sum_exp_two_families (N := N) hρ
    (ν := fun _ => gaussianReal 0 1) (fun _ => hγ) b c S
  simp only [zero_add] at hF
  have hle := integral_mono hF ((integrable_const (Real.log 2)).fun_add hG) fun z => ?_
  · simp only [integral_add (integrable_const _) hG, integral_const, probReal_univ, one_smul,
      integral_prod _ hF, integral_prod _ hG] at hle
    exact hle
  have h := log_integral_exp_sum_piecewise_mul_coef_le hb hT hDm hD S (fun k => w k.1 * z.1 k) z.2
  have e (k : Fin m × Fin N) (p : (Fin N → ℤˣ) × EuclideanSpace ℝ (Fin m)) :
      {k : Fin m × Fin N | k.1 ∈ S}.piecewise z.1 z.2 k * (w k.1 * coef[b, N, D] k p) =
      {k : Fin m × Fin N | k.1 ∈ S}.piecewise (fun k => w k.1 * z.1 k) z.2 k *
        coef[b, N, D] k p := by
    by_cases hk : k.1 ∈ S
    · simp only [Set.piecewise, mem_ofPred_eq, hk, ite_true]
      ring
    · simp only [Set.piecewise, mem_ofPred_eq, hk, ite_false, hw1 _ hk, one_mul]
  simp only [e]
  refine h.trans (add_le_add_right (Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => Real.exp_le_exp.2
      (add_le_add_left (Finset.sum_le_sum fun a _ => ?_) _)) (by positivity))) _)
  have e2 : patternField[N, σ, fun i => w a * z.1 (a, i)] =
      w a * patternField[N, σ, fun i => z.1 (a, i)] := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2]
  have h3 := mul_le_mul_of_nonneg_right (hw a) (sq_nonneg patternField[N, σ, fun i => z.1 (a, i)])
  linarith

/-- **Replacement of the patterns with small coefficients.** Let the entries of `m` patterns be
independent with mean `0`, variance `1` and values in `[-R, R]`. For every member `j` of a finite
family let `S j` be a set of patterns and let `w j` be weights of the patterns, with
`b (w j a)² ≤ c`, and `w j a = 1` for `a ∉ S j`. Consider the linear energy for the patterns
`w j a • x a` on the set of the `z` with `‖z‖² ≤ T` and `|z a| ≤ δ √N` for all `a ∉ S j`. Let `P`
be a bound for the mean free energy of the Gaussian model together with the patterns of `S j`, where
the fields of the latter have the energy `c y² / 2`. Then the mean of the logarithm of the sum over
`j` of the partition functions of the linear energies is at most `log 2 + P` plus an error. -/
theorem integral_log_sum_linear_le (hb : 0 ≤ b) (hc : 0 ≤ c) (hN : N ≠ 0) [Nonempty (Fin m)]
    (hT0 : 0 ≤ T) {ρ : Fin m × Fin N → Measure ℝ} [∀ k, IsProbabilityMeasure (ρ k)] {R : ℝ}
    (h0 : ∀ k, ∫ y, y ∂ρ k = 0) (h1 : ∀ k, ∫ y, y ^ 2 ∂ρ k = 1) (hR : ∀ k, ∀ᵐ y ∂ρ k, |y| ≤ R)
    {J : Type*} [Fintype J] [Nonempty J] (S : J → Finset (Fin m)) {w : J → Fin m → ℝ}
    (hw : ∀ j a, b * w j a ^ 2 ≤ c) (hw1 : ∀ j, ∀ a ∉ S j, w j a = 1) {δ B P : ℝ} (hδ : 0 ≤ δ)
    (hB : R ^ 3 * Real.exp (2 * (√b * δ) * R) +
      ∫ y, |y| ^ 3 * Real.exp (2 * (√b * δ) * |y|) ∂gaussianReal 0 1 ≤ B)
    (hP : ∀ j, ∫ x : Fin m × Fin N → ℝ, ∫ g : Fin m × Fin N → ℝ,
      Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ a ∈ S j, c / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2 +
          ∑ a, b / 2 * patternField[N, σ, fun i => g (a, i)] ^ 2))
      ∂(Measure.pi fun _ => gaussianReal 0 1) ∂Measure.pi ρ ≤ P)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ x : Fin m × Fin N → ℝ, Real.log (∑ j, ∫ p, Real.exp (∑ l, x l * (w j l.1 *
      coef[b, N, {z | ‖z‖ ^ 2 ≤ T ∧ ∀ a ∉ S j, |z a| ≤ δ * √N}] l p))
        ∂signGaussian[N, m]) ∂Measure.pi ρ ≤
      Real.log 2 + P + Real.exp (2 * (√b * δ) * 1) * B * (√b * δ * (c * T)) +
        (Real.log (Fintype.card J) / t + 2 * R ^ 2 * (c * T) * t) := by
  have hNe : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
  let D (j : J) : Set (EuclideanSpace ℝ (Fin m)) :=
    {z | ‖z‖ ^ 2 ≤ T ∧ ∀ a ∉ S j, |z a| ≤ δ * √N}
  have hDm (j : J) : MeasurableSet (D j) := measurableSet_ballOutside _ _ _
  have hD (j : J) : ∀ z ∈ D j, ‖z‖ ^ 2 ≤ T := fun z hz => hz.1
  have hρ2 (k : Fin m × Fin N) : MemLp id 2 (ρ k) :=
    .of_bound aestronglyMeasurable_id R ((hR k).mono fun y hy => hy)
  have hγ2 : MemLp id 2 (gaussianReal 0 1) := IsGaussian.memLp_id _ 2 (by simp)
  have key := integral_log_sum_integral_exp_add_sum_mul_le_of_piecewise
    (η := signGaussian[N, m]) (w := fun _ _ => 0) (W := 0)
    (φ := fun j k p => w j k.1 * coef[b, N, D j] k p)
    (A := fun j => {k : Fin m × Fin N | k.1 ∈ S j}) (c := √b * δ) (s := c * T)
    (μ := ρ) (ν := fun _ => gaussianReal 0 1) (m := 1) (B := B) (D := Real.log 2 + P) hR
    (fun k => by simp [h0 k]) (fun k => by rw [h1 k, integral_sq_gaussianReal_zero_one])
    (fun k => (hγ2.integrable one_le_two).abs)
    (fun k => integrable_abs_pow_three_mul_exp_gaussianReal (by positivity)) (fun k => ?_)
    (fun k => (integrable_and_integral_abs_le_sqrt aestronglyMeasurable_id (hρ2 k).integrable_sq
      (h1 k).le).2.trans_eq Real.sqrt_one)
    (fun k => (integrable_and_integral_abs_le_sqrt aestronglyMeasurable_id hγ2.integrable_sq
      integral_sq_gaussianReal_zero_one.le).2.trans_eq Real.sqrt_one)
    (fun j => measurable_const) (fun j a => by simp)
    (fun j k => (measurable_coef (hDm j) k).const_mul _)
    (fun j p => (Finset.sum_le_sum fun k _ => sq_mul_coef_le hb hc (hw j k.1) k p).trans
      (sum_sq_coef_le hc hT0 (hD j) p)) (by positivity)
    (fun j l hl p => by
      rw [hw1 j _ hl, one_mul]
      exact abs_coef_ballOutside_le hN hδ _ hl p) (fun j => ?_) ht0 ht1
  · simpa only [zero_add] using key
  · refine le_trans (add_le_add_left ?_ _) hB
    refine (integral_mono_of_nonneg (ae_of_all _ fun y => by positivity) (integrable_const
      (R ^ 3 * Real.exp (2 * (√b * δ) * R))) ((hR k).mono fun y hy => ?_)).trans_eq (by simp)
    have hR0 := (abs_nonneg y).trans hy
    beta_reduce
    gcongr
  · simp only [zero_add]
    exact (integral_integral_log_integral_exp_piecewise_le hb hc hT0 (hDm j) (hD j) hρ2 _ (hw j)
      (hw1 j)).trans (add_le_add_right (hP j) _)

/-- **The upper tail of the free energy of the linear energies.** If the mean of the logarithm of
the sum over `j` of the partition functions of the linear energies for the patterns `w j a • x a` is
at most `Y`, then this logarithm exceeds `Y + u` with probability at most `exp (-u² / (2 v))`, for
`v ≥ (2 R)² c T`. -/
theorem measureReal_le_log_sum_linear_le (hb : 0 ≤ b) (hc : 0 ≤ c) (hT0 : 0 ≤ T)
    {ρ : Fin m × Fin N → Measure ℝ} [∀ k, IsProbabilityMeasure (ρ k)] {R : ℝ}
    (hR : ∀ k, ∀ᵐ y ∂ρ k, |y| ≤ R) {J : Type*} [Fintype J] [Nonempty J]
    {D : J → Set (EuclideanSpace ℝ (Fin m))} (hDm : ∀ j, MeasurableSet (D j))
    (hD : ∀ j, ∀ z ∈ D j, ‖z‖ ^ 2 ≤ T) {w : J → Fin m → ℝ} (hw : ∀ j a, b * w j a ^ 2 ≤ c) {Y : ℝ}
    (hY : ∫ x : Fin m × Fin N → ℝ, Real.log (∑ j, ∫ p, Real.exp (∑ l, x l * (w j l.1 *
      coef[b, N, D j] l p)) ∂signGaussian[N, m]) ∂Measure.pi ρ ≤ Y)
    {u : ℝ} (hu : 0 ≤ u) {v : ℝ≥0} (hv : (2 * R) ^ 2 * (c * T) ≤ v) :
    (Measure.pi ρ).real {x | Y + u ≤ Real.log (∑ j, ∫ p, Real.exp (∑ l, x l * (w j l.1 *
      coef[b, N, D j] l p)) ∂signGaussian[N, m])} ≤ Real.exp (-(u ^ 2 / (2 * v))) := by
  have h := (hasSubgammaMGF_log_sum_integral_exp_add_sum_mul_sub_integral
    (η := signGaussian[N, m]) (w := fun (_ : J) _ => 0) (W := 0)
    (φ := fun j l p => w j l.1 * coef[b, N, D j] l p) hR (fun _ => measurable_const)
    (fun _ _ => by simp) (fun j l => (measurable_coef (hDm j) l).const_mul _)
    (fun j p => (Finset.sum_le_sum fun k _ => sq_mul_coef_le hb hc (hw j k.1) k p).trans
      (sum_sq_coef_le hc hT0 (hD j) p)) hv).measureReal_ge_le hu
  rw [NNReal.coe_zero, zero_mul, add_zero] at h
  simp only [zero_add] at h
  refine (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)).trans (h.trans_eq (by ring_nf))
  have hx' : _ ≤ _ := hx
  change u ≤ _ - _
  linarith

/-- The constants for which the errors of the replacement are small. -/
theorem exists_replacement_error_le (b : ℝ) {r A ε : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (hε : 0 < ε) : ∃ δ t B : ℝ, 0 < δ ∧ 0 < t ∧ t ≤ 1 ∧ r ^ 3 * Real.exp (2 * (√b * δ) * r) +
        ∫ y, |y| ^ 3 * Real.exp (2 * (√b * δ) * |y|) ∂gaussianReal 0 1 ≤ B ∧
      Real.exp (2 * (√b * δ)) * B * (√b * δ * A) + 2 * r ^ 2 * A * t ≤ ε := by
  set B := r ^ 3 * Real.exp (2 * √b * r) +
    ∫ y, |y| ^ 3 * Real.exp (2 * √b * |y|) ∂gaussianReal 0 1 with hB
  have hB0 : 0 ≤ B := add_nonneg (by positivity) (integral_nonneg fun y => by positivity)
  obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      Real.exp (2 * √b) * B * (√b * A) * δ ≤ ε / 2 :=
    exists_pos_le_one_mul_le (by positivity) (by positivity)
  obtain ⟨t, ht0, ht1, htε⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 2 * r ^ 2 * A * t ≤ ε / 2 :=
    exists_pos_le_one_mul_le (by positivity) (by positivity)
  have hbδ : √b * δ ≤ √b := mul_le_of_le_one_right (Real.sqrt_nonneg _) hδ1
  refine ⟨δ, t, B, hδ0, ht0, ht1, add_le_add (by gcongr)
    (integral_abs_pow_three_mul_exp_mono (by positivity) hbδ), ?_⟩
  have h2 : Real.exp (2 * (√b * δ)) * B * (√b * δ * A) ≤
      Real.exp (2 * √b) * B * (√b * A) * δ := by
    calc _ = Real.exp (2 * (√b * δ)) * (B * (√b * A) * δ) := by ring
      _ ≤ Real.exp (2 * √b) * (B * (√b * A) * δ) := by gcongr
      _ = _ := by ring
  linarith

end SpinGlasses.HopfieldLinear
