/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
public import TauCeti.Probability.Distributions.Rademacher.Basic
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
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Order.Interval.UnitIoo
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.SquareLinearizationBall
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LinearEnergyRetainedEntries
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LinearEnergyUniversality
import LeanMachineLearning.ForMathlib.Probability.Gibbs.QuadraticEnergyVariance
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.MatrixNormMoment
import LeanMachineLearning.ForMathlib.Topology.Order.TendstoAtTopOfRatio
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldCondensedPattern
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldRetainedPatterns
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawUniversality
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PressureDifferentiability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticTruncation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticUniformField
import TauCeti.MeasureTheory.Function.Lp.Pi

/-!
# The limit of the free energy of the Hopfield model with random signs

The energy of the Hopfield model is `∑ₐ b (N^{-1/2} σ · xₐ)² / 2` with `M N` independent patterns
`xₐ` and `M N / N → α > 0`. This file proves an upper bound for the free energy per spin for
patterns with independent bounded entries, which agrees with the lower bound of
`HopfieldCondensedPattern.lean` if one pattern has the entries `±1`. So for random signs the limit
exists at every temperature and every load. It is the limit `P` for Gaussian patterns with the
additional energy `N b R² / 2`, where `R` is the overlap of `σ` with one fixed vector of signs.

The difficulty is that the entries cannot be replaced by Gaussian variables one at a time, because a
few patterns can have a large overlap with `σ`. The proof has four steps.

* A standard Gaussian vector `z` makes the energy linear in the entries: the partition function is
  the average of `exp (√(b / N) ∑ₐ zₐ (σ · xₐ))` over `σ` and `z`. If the operator norm of the
  matrix of the patterns is of order `√N`, then the restriction to a ball `‖z‖² ≤ L N` costs at
  most a factor `2`.
* In this ball, at most `k` coordinates satisfy `|zₐ| > δ √N`, where `k` depends only on `L` and
  `δ`. So the ball is covered by at most `M ^ k` sets, and in each of them the coordinates are
  small outside a set `S` of at most `k` patterns.
* On each of these sets the entries of the patterns outside `S` have small coefficients and can be
  replaced by Gaussian variables. The logarithm of the sum over all sets is controlled by the upper
  tail of each term, because `log (M ^ k)` is small compared with `N`.
* A model with Gaussian patterns and at most `k` retained patterns has a free energy per spin of at
  most `P + ε`, by `HopfieldRetainedPatterns.lean`.

## Main results

* `SpinGlasses.eventually_forall_integral_perceptronFreeEnergy_half_mul_sq_le`: the upper bound,
  uniformly in the laws of the entries.
* `SpinGlasses.tendsto_integral_perceptronFreeEnergy_half_mul_sq_of_abs_le`: the limit for bounded
  entries if one pattern has the entries `±1`.
* `SpinGlasses.memLp_and_variance_perceptronFreeEnergy_half_mul_sq_le`,
  `SpinGlasses.tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_sub_of_abs_le`: the variance of
  the free energy is of order `N`, and the convergence holds in `L¹`.
* `SpinGlasses.exists_tendsto_integral_rademacher_isLUB`: the limit for random signs as a supremum
  over one uniform field.

## References

* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306, Theorem 1.4 and Corollary 1.5: the limit for random signs. The
  idea to retain the patterns with a large coordinate `zₐ` and to replace all others is from this
  paper. The treatment of the retained patterns here is different.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set TauCeti.Probability
open scoped Matrix NNReal RealInnerProductSpace Matrix.Norms.L2Operator

namespace SpinGlasses

open scoped IsingPerturbation

variable {b T : ℝ} {N m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}

/-- The coefficient of the entry `k = (a, i)` at the configuration `p = (σ, z)`: it is
`√(b / N) z a σ i` for `z ∈ D` and `0` otherwise. -/
local notation "coef[" b ", " N ", " D "]" => fun (k : Fin _ × Fin N)
  (p : (Fin N → ℤˣ) × EuclideanSpace ℝ (Fin _)) =>
    Set.indicator D (fun z => √b * (√((N : ℕ) : ℝ))⁻¹ * z (Prod.fst k)) (Prod.snd p) *
      ((Prod.fst p (Prod.snd k) : ℤ) : ℝ)

/-- The law of the pair `(σ, z)`: uniform signs and an independent standard Gaussian vector. -/
local notation "signGaussian[" N ", " m "]" =>
  Measure.prod (uniformOn (univ : Set (Fin N → ℤˣ))) (stdGaussian (EuclideanSpace ℝ (Fin m)))

private theorem sum_mul_coef (x : Fin m × Fin N → ℝ) (σ : Fin N → ℤˣ)
    (z : EuclideanSpace ℝ (Fin m)) :
    ∑ k, x k * coef[b, N, D] k (σ, z) = D.indicator (fun z => ⟪z, WithLp.toLp 2 fun a =>
      √b * patternField[N, σ, fun i => x (a, i)]⟫) z := by
  by_cases hz : z ∈ D
  · simp only [indicator_of_mem hz, Fintype.sum_prod_type, PiLp.inner_apply, dotProduct,
      Finset.mul_sum, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
  · simp [indicator_of_notMem hz]

private theorem half_norm_sq_toLp (hb : 0 ≤ b) (x : Fin m → Fin N → ℝ) (σ : Fin N → ℤˣ) :
    ‖(WithLp.toLp 2 fun a => √b * patternField[N, σ, x a] : EuclideanSpace ℝ (Fin m))‖ ^ 2 / 2 =
      ∑ a, b / 2 * patternField[N, σ, x a] ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt hb, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => by ring

private theorem sum_sq_coef_le (hb : 0 ≤ b) (hT : 0 ≤ T) (hD : ∀ z ∈ D, ‖z‖ ^ 2 ≤ T)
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

private theorem measurable_coef (hD : MeasurableSet D) (k : Fin m × Fin N) :
    Measurable (coef[b, N, D] k) := by
  have h : Measurable (D.indicator fun z : EuclideanSpace ℝ (Fin m) =>
    √b * (√((N : ℕ) : ℝ))⁻¹ * z k.1) := Measurable.indicator (by fun_prop) hD
  exact (h.comp measurable_snd).mul (by fun_prop)

private theorem abs_coef_le (hb : 0 ≤ b) (hT : 0 ≤ T) (hD : ∀ z ∈ D, ‖z‖ ^ 2 ≤ T)
    (k : Fin m × Fin N) (p : (Fin N → ℤˣ) × EuclideanSpace ℝ (Fin m)) :
    |coef[b, N, D] k p| ≤ √(b * T) :=
  Real.abs_le_sqrt ((Finset.single_le_sum (fun j _ => sq_nonneg (coef[b, N, D] j p))
    (Finset.mem_univ k)).trans (sum_sq_coef_le hb hT hD p))

private theorem integrable_exp_sum_mul_coef (hb : 0 ≤ b) (hT : 0 ≤ T) (hDm : MeasurableSet D)
    (hD : ∀ z ∈ D, ‖z‖ ^ 2 ≤ T) (x : Fin m × Fin N → ℝ) :
    Integrable (fun p => Real.exp (∑ k, x k * coef[b, N, D] k p)) signGaussian[N, m] := by
  have hm := measurable_coef (b := b) (N := N) hDm
  refine integrable_exp_of_ae_le (C := ∑ k, |x k| * √(b * T)) (by fun_prop)
    (ae_of_all _ fun p => Finset.sum_le_sum fun k _ => (le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_coef_le hb hT hD k p) (abs_nonneg _)

private theorem one_le_integral_exp_sum_mul_coef (hb : 0 ≤ b) (hT : 0 ≤ T) (hDm : MeasurableSet D)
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

private theorem integral_exp_inner_eq (hb : 0 ≤ b) (x : Fin m → Fin N → ℝ) (σ : Fin N → ℤˣ) :
    ∫ z, Real.exp ⟪z, WithLp.toLp 2 fun a => √b * patternField[N, σ, x a]⟫
      ∂stdGaussian (EuclideanSpace ℝ (Fin m)) =
      Real.exp (∑ a, b / 2 * patternField[N, σ, x a] ^ 2) := by
  rw [← half_norm_sq_toLp hb, ← integral_exp_inner_stdGaussian]
  exact integral_congr_ae (.of_forall fun z => congrArg _ (real_inner_comm _ _))

/-- For fixed signs, the exponential of the energy is at most `1 + exp ⟪z, u⟫`, where `u` is the
vector of the scaled fields, and it is integrable. -/
private theorem integrable_and_integral_exp_indicator_inner_le (hDm : MeasurableSet D)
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
private theorem integral_exp_sum_mul_coef_eq (hb : 0 ≤ b) (hT : 0 ≤ T) (hDm : MeasurableSet D)
    (hD : ∀ z ∈ D, ‖z‖ ^ 2 ≤ T) (x : Fin m × Fin N → ℝ) :
    ∫ p, Real.exp (∑ k, x k * coef[b, N, D] k p) ∂signGaussian[N, m] =
      (2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, ∫ z, Real.exp (D.indicator (fun z => ⟪z, WithLp.toLp 2 fun a =>
        √b * patternField[N, σ, fun i => x (a, i)]⟫) z) ∂stdGaussian _ := by
  rw [integral_prod _ (integrable_exp_sum_mul_coef hb hT hDm hD x),
    TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]
  simp only [sum_mul_coef]
  simp

/-- The partition function of the linear energy is at most `1` plus the one of the squares. -/
private theorem integral_exp_sum_mul_coef_le (hb : 0 ≤ b) (hT : 0 ≤ T) (hDm : MeasurableSet D)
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
private theorem inv_two_pow_mul_sum_exp_le_two_mul_sum_integral (hb : 0 ≤ b) {J : Type*} [Fintype J]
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
private theorem exists_forall_notMem_image_abs_le [Nonempty (Fin m)] {k : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {z : EuclideanSpace ℝ (Fin m)} (hz : ‖z‖ ^ 2 ≤ (k + 1) * r ^ 2) :
    ∃ j : Fin k → Fin m, ∀ a ∉ Finset.univ.image j, |z a| ≤ r := by
  obtain ⟨j, hj⟩ := Finset.exists_subset_image_univ (κ := Fin k) _ ((Finset.card_filter_lt_abs_le
    (s := Finset.univ) (x := z) hr (by rwa [← EuclideanSpace.real_norm_sq_eq])).trans_eq
      (Fintype.card_fin k).symm)
  exact ⟨j, fun a ha => not_lt.1 fun h => ha (hj (by simpa using h))⟩

private theorem measurableSet_ballOutside (T r : ℝ) (S : Finset (Fin m)) :
    MeasurableSet {z : EuclideanSpace ℝ (Fin m) | ‖z‖ ^ 2 ≤ T ∧ ∀ a ∉ S, |z a| ≤ r} :=
  have h0 : MeasurableSet {z : EuclideanSpace ℝ (Fin m) | ‖z‖ ^ 2 ≤ T} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  h0.inter (by
    have h : {z : EuclideanSpace ℝ (Fin m) | ∀ a ∉ S, |z a| ≤ r} =
        ⋂ a ∈ (Sᶜ : Finset (Fin m)), {z | |z a| ≤ r} := by ext; simp
    exact h ▸ Finset.measurableSet_biInter _ fun a _ =>
      measurableSet_le (by fun_prop) (by fun_prop))

/-- The coefficients of the entries outside the patterns in `S` are small. -/
private theorem abs_coef_ballOutside_le (hN : N ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) (S : Finset (Fin m))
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
private theorem log_integral_exp_sum_piecewise_mul_coef_le (hb : 0 ≤ b) (hT : 0 ≤ T)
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
private theorem integrable_log_sum_exp_two_families {μ ν : Fin m × Fin N → Measure ℝ}
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)]
    (hμ : ∀ k, MemLp id 2 (μ k)) (hν : ∀ k, MemLp id 2 (ν k)) (S : Finset (Fin m)) :
    Integrable (fun z : (Fin m × Fin N → ℝ) × (Fin m × Fin N → ℝ) =>
      Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
        ∑ a ∈ S, b / 2 * patternField[N, σ, fun i => z.1 (a, i)] ^ 2 +
          ∑ a, b / 2 * patternField[N, σ, fun i => z.2 (a, i)] ^ 2)))
      ((Measure.pi μ).prod (Measure.pi ν)) := by
  have h (κ : Fin m × Fin N → Measure ℝ) [∀ k, IsProbabilityMeasure (κ k)]
      (hκ : ∀ k, MemLp id 2 (κ k)) (σ : Fin N → ℤˣ) (a : Fin m) :
      Integrable (fun x : Fin m × Fin N → ℝ =>
        b / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2) (Measure.pi κ) := by
    have h1 : MemLp (fun x : Fin m × Fin N → ℝ => patternField[N, σ, fun i => x (a, i)]) 2
        (Measure.pi κ) := memLp_finsetSum _ fun i _ =>
      MemLp.const_mul (f := fun x : Fin m × Fin N → ℝ => x (a, i))
        (TauCeti.memLp_comp_eval κ (fun _ _ => inferInstance) (hκ (a, i))) _
    exact h1.integrable_sq.const_mul _
  simp only [log_inv_two_pow_mul_sum_exp]
  refine integrable_log_sum_exp fun σ => (integrable_const _).add (Integrable.add ?_ ?_)
  · exact integrable_finsetSum _ fun a _ => (h μ hμ σ a).comp_fst _
  · exact integrable_finsetSum _ fun a _ => (h ν hν σ a).comp_snd _

/-- The logarithm of the partition function of the squares: a bound by the linear energies on the
cover, with an error for the patterns with a large operator norm. -/
private theorem log_inv_two_pow_mul_sum_exp_le (hb : 0 ≤ b) {J : Type*} [Fintype J] [Nonempty J]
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

/-- Independent centered coordinates in `[-R, R]` are sub-Gaussian with variance proxy `R²`. -/
private theorem exists_hasSubgaussianMGF_eval_pi {K : Type*} [Fintype K] {ρ : K → Measure ℝ}
    [∀ k, IsProbabilityMeasure (ρ k)] {R : ℝ} (hR0 : 0 < R) (h0 : ∀ k, ∫ y, y ∂ρ k = 0)
    (hR : ∀ k, ∀ᵐ y ∂ρ k, |y| ≤ R) :
    ∃ c : ℝ≥0, (c : ℝ) = R ^ 2 ∧
      ∀ k, HasSubgaussianMGF (fun x : K → ℝ => x k) c (Measure.pi ρ) := by
  refine ⟨(‖R - -R‖₊ / 2) ^ 2, ?_, fun k => ?_⟩
  · have h : ‖R - -R‖ = 2 * R := by
      rw [sub_neg_eq_add, ← two_mul, Real.norm_of_nonneg (by positivity)]
    rw [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, h]
    simp
  · refine .of_map (X := id) (measurable_pi_apply k).aemeasurable ?_
    rw [(measurePreserving_eval ρ k).map_eq]
    exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (X := id) aemeasurable_id
      ((hR k).mono fun y hy => abs_le.1 hy) (h0 k)

/-- The fourth moment of the operator norm of a matrix with independent centered entries in
`[-R, R]` is at most a constant times `R⁴ (1 + N + m)²`. -/
private theorem integrable_and_integral_opNorm_pow_four_le {ρ : Fin m × Fin N → Measure ℝ}
    [∀ k, IsProbabilityMeasure (ρ k)] {R : ℝ} (hR0 : 0 < R) (h0 : ∀ k, ∫ y, y ∂ρ k = 0)
    (hR : ∀ k, ∀ᵐ y ∂ρ k, |y| ≤ R) :
    Integrable (fun x : Fin m × Fin N → ℝ => (‖Matrix.of fun a i => x (a, i)‖ ^ 2) ^ 2)
        (Measure.pi ρ) ∧
      ∫ x : Fin m × Fin N → ℝ, (‖Matrix.of fun a i => x (a, i)‖ ^ 2) ^ 2 ∂Measure.pi ρ ≤
        (64 * R ^ 2) ^ 2 * (2 ^ 2 * (2 ^ 2 + (1 + 2 * ((N : ℝ) + m)) ^ 2)) := by
  obtain ⟨c, hc, hs⟩ := exists_hasSubgaussianMGF_eval_pi (ρ := ρ) hR0 h0 hR
  obtain ⟨h1, h2⟩ := iIndepFun.integral_l2_opNorm_sq_div_pow_le
    (A := fun x : Fin m × Fin N → ℝ => Matrix.of fun a i => x (a, i))
    (iIndepFun_pi (μ := ρ) (X := fun _ => id) fun _ => aemeasurable_id) (fun a i => hs (a, i)) 2
  rw [hc] at h1 h2
  have he (y : ℝ) : (y ^ 2) ^ 2 = (64 * R ^ 2) ^ 2 * (y ^ 2 / (64 * R ^ 2)) ^ 2 := by
    field_simp
  simp only [he ‖_‖, integral_const_mul]
  refine ⟨h1.const_mul _, mul_le_mul_of_nonneg_left (h2.trans_eq ?_) (by positivity)⟩
  simp

/-- `|y| ^ 3 exp (2 c |y|)` is integrable for the standard Gaussian law. -/
private theorem integrable_abs_pow_three_mul_exp_gaussianReal {c : ℝ}
    (hc : 0 ≤ 2 * c) :
    Integrable (fun y => |y| ^ 3 * Real.exp (2 * c * |y|)) (gaussianReal 0 1) :=
  have h (t : ℝ) : Integrable (fun y => Real.exp (t * y)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal t
  have h1 := integrable_pow_abs_mul_exp_add_of_integrable_exp_mul (X := fun y : ℝ => y) (v := 0)
    (h (0 + (2 * c + 1))) (h (0 - (2 * c + 1))) hc (by rw [abs_of_nonneg] <;> linarith) 3
  by simpa using h1

/-- For the standard Gaussian law, the mean of `|y| ^ 3 exp (2 c |y|)` is nondecreasing in
`c ≥ 0`. -/
private theorem integral_abs_pow_three_mul_exp_mono {c c' : ℝ} (hc : 0 ≤ c) (h : c ≤ c') :
    ∫ y, |y| ^ 3 * Real.exp (2 * c * |y|) ∂gaussianReal 0 1 ≤
      ∫ y, |y| ^ 3 * Real.exp (2 * c' * |y|) ∂gaussianReal 0 1 := by
  have hc' := hc.trans h
  refine integral_mono (integrable_abs_pow_three_mul_exp_gaussianReal (by positivity))
    (integrable_abs_pow_three_mul_exp_gaussianReal (by positivity)) fun y => ?_
  beta_reduce
  gcongr

/-- The mean free energy of the linear energy, with random patterns `x a` for `a ∈ S` and Gaussian
patterns for `a ∉ S`, is at most `log 2` plus the one of the squares of the fields. -/
private theorem integral_integral_log_integral_exp_piecewise_le (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hDm : MeasurableSet D) (hD : ∀ z ∈ D, ‖z‖ ^ 2 ≤ T) {ρ : Fin m × Fin N → Measure ℝ}
    [∀ k, IsProbabilityMeasure (ρ k)] (hρ : ∀ k, MemLp id 2 (ρ k)) (S : Finset (Fin m)) :
    ∫ x : Fin m × Fin N → ℝ, ∫ g : Fin m × Fin N → ℝ, Real.log (∫ p, Real.exp (
        ∑ k, {k : Fin m × Fin N | k.1 ∈ S}.piecewise x g k * coef[b, N, D] k p)
          ∂signGaussian[N, m]) ∂(Measure.pi fun _ => gaussianReal 0 1) ∂Measure.pi ρ ≤
      Real.log 2 + ∫ x : Fin m × Fin N → ℝ, ∫ g : Fin m × Fin N → ℝ,
        Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
          ∑ a ∈ S, b / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2 +
            ∑ a, b / 2 * patternField[N, σ, fun i => g (a, i)] ^ 2))
        ∂(Measure.pi fun _ => gaussianReal 0 1) ∂Measure.pi ρ := by
  have hγ : MemLp id 2 (gaussianReal 0 1) := IsGaussian.memLp_id _ 2 (by simp)
  have hF := integrable_log_integral_exp_add_sum_piecewise_mul (η := signGaussian[N, m])
    (w := fun _ => 0) (W := 0) (φ := coef[b, N, D]) (C := √(b * T)) (μ := ρ)
    (ν := fun _ => gaussianReal 0 1) {k : Fin m × Fin N | k.1 ∈ S}
    (fun l => ((hρ l).integrable one_le_two).abs) (fun l => (hγ.integrable one_le_two).abs)
    measurable_const (fun a => by simp) (measurable_coef hDm) (abs_coef_le hb hT hD)
  have hG := integrable_log_sum_exp_two_families (b := b) (N := N) hρ
    (ν := fun _ => gaussianReal 0 1) (fun _ => hγ) S
  simp only [zero_add] at hF
  have hle := integral_mono hF ((integrable_const (Real.log 2)).fun_add hG) fun z =>
    log_integral_exp_sum_piecewise_mul_coef_le hb hT hDm hD S z.1 z.2
  simp only [integral_add (integrable_const _) hG, integral_const, probReal_univ, one_smul,
    integral_prod _ hF, integral_prod _ hG] at hle
  exact hle

/-- A bound `Y` for the linear energies on a cover of the ball gives a bound for the squares of the
fields. The error is the one for patterns with a large operator norm. -/
private theorem integral_log_sum_exp_sq_le_of_cover (hb : 0 ≤ b) {J : Type*} [Fintype J]
    [Nonempty J] {D : J → Set (EuclideanSpace ℝ (Fin m))} (hDm : ∀ j, MeasurableSet (D j))
    {ρ : Fin m × Fin N → Measure ℝ} [∀ k, IsProbabilityMeasure (ρ k)] {R : ℝ} (hR0 : 0 < R)
    (h0 : ∀ k, ∫ y, y ∂ρ k = 0) (hR : ∀ k, ∀ᵐ y ∂ρ k, |y| ≤ R)
    {Q Y : ℝ} (hQ : 0 < Q) (hT : 4 * (m + b * Q) ≤ T)
    (hD : ∀ j, ∀ z ∈ D j, ‖z‖ ^ 2 ≤ T) (hcov : ∀ z, ‖z‖ ^ 2 ≤ T → ∃ j, z ∈ D j)
    (hY : ∫ x : Fin m × Fin N → ℝ, Real.log (∑ j, ∫ p, Real.exp (∑ k, x k * coef[b, N, D j] k p)
      ∂signGaussian[N, m]) ∂Measure.pi ρ ≤ Y) :
    ∫ x : Fin m × Fin N → ℝ, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ a, b / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2)) ∂Measure.pi ρ ≤
      Real.log 2 + Y +
      b / (2 * Q) * ((64 * R ^ 2) ^ 2 * (2 ^ 2 * (2 ^ 2 + (1 + 2 * ((N : ℝ) + m)) ^ 2))) := by
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  have hpow := integrable_and_integral_opNorm_pow_four_le hR0 h0 hR
  have hρ1 (l : Fin m × Fin N) : Integrable (fun y => |y|) (ρ l) :=
    .of_bound (by fun_prop) R ((hR l).mono fun y hy => by simpa using hy)
  have hi (j : J) : Integrable (fun x : Fin m × Fin N → ℝ =>
      Real.log (∫ p, Real.exp (∑ l, x l * coef[b, N, D j] l p) ∂signGaussian[N, m]))
      (Measure.pi ρ) := by
    simpa only [zero_add] using integrable_log_integral_exp_add_sum_mul (η := signGaussian[N, m])
      (w := fun _ => 0) (A := 0) (φ := coef[b, N, D j]) (c := √(b * T)) hρ1 measurable_const
      (fun a => by simp) (measurable_coef (hDm j)) (abs_coef_le hb hT0 (hD j))
  have hpos (j : J) (x : Fin m × Fin N → ℝ) :
      0 < ∫ p, Real.exp (∑ l, x l * coef[b, N, D j] l p) ∂signGaussian[N, m] :=
    zero_lt_one.trans_le (one_le_integral_exp_sum_mul_coef hb hT0 (hDm j) (hD j) x)
  have hi' : Integrable (fun x : Fin m × Fin N → ℝ => Real.log (∑ j,
      ∫ p, Real.exp (∑ l, x l * coef[b, N, D j] l p) ∂signGaussian[N, m])) (Measure.pi ρ) := by
    simpa only [Real.exp_log (hpos _ _)] using integrable_log_sum_exp hi
  refine (integral_mono_of_nonneg (ae_of_all (Measure.pi ρ) fun x : Fin m × Fin N → ℝ =>
    Real.log_nonneg (Finset.one_le_inv_mul_sum_exp (by positivity) (by simp) fun σ _ =>
      (by positivity : 0 ≤ ∑ a, b / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2)))
    (((integrable_const (Real.log 2)).fun_add hi').fun_add (hpow.1.const_mul (b / (2 * Q))))
    (ae_of_all _ fun x => log_inv_two_pow_mul_sum_exp_le hb hDm hQ hT hD hcov x fun σ =>
      sum_sq_patternField_le (fun a i => x (a, i)) σ)).trans ?_
  simp only [integral_add ((integrable_const _).fun_add hi') (hpow.1.const_mul _),
    integral_add (integrable_const _) hi', integral_const_mul, integral_const, probReal_univ,
    one_smul]
  exact add_le_add (add_le_add_right hY _) (mul_le_mul_of_nonneg_left hpow.2 (by positivity))

/-- **The bound for a finite number of spins.** Let the entries of `m` patterns be independent with
mean `0`, variance `1` and values in `[-R, R]`. Let `P` be a bound for the mean free energy of the
Gaussian model with at most `k` retained patterns. Then the mean free energy is at most `P` plus the
errors of the four steps of the proof. -/
private theorem integral_log_sum_exp_sq_le (hb : 0 ≤ b) (hN : N ≠ 0) [Nonempty (Fin m)]
    {ρ : Fin m × Fin N → Measure ℝ} [∀ k, IsProbabilityMeasure (ρ k)] {R : ℝ} (hR0 : 0 < R)
    (h0 : ∀ k, ∫ y, y ∂ρ k = 0) (h1 : ∀ k, ∫ y, y ^ 2 ∂ρ k = 1) (hR : ∀ k, ∀ᵐ y ∂ρ k, |y| ≤ R)
    {Q δ B P : ℝ} {k : ℕ} (hQ : 0 < Q) (hT : 4 * (m + b * Q) ≤ T) (hδ : 0 ≤ δ)
    (hk : T ≤ (k + 1) * (δ * √N) ^ 2)
    (hB : R ^ 3 * Real.exp (2 * (√b * δ) * R) +
      ∫ y, |y| ^ 3 * Real.exp (2 * (√b * δ) * |y|) ∂gaussianReal 0 1 ≤ B)
    (hP : ∀ S : Finset (Fin m), S.card ≤ k → ∫ x : Fin m × Fin N → ℝ, ∫ g : Fin m × Fin N → ℝ,
      Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
        ∑ a ∈ S, b / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2 +
          ∑ a, b / 2 * patternField[N, σ, fun i => g (a, i)] ^ 2))
      ∂(Measure.pi fun _ => gaussianReal 0 1) ∂Measure.pi ρ ≤ P)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ x : Fin m × Fin N → ℝ, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ a, b / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2)) ∂Measure.pi ρ ≤
      Real.log 2 + (Real.log 2 + P + Real.exp (2 * (√b * δ) * 1) * B * (√b * δ * (b * T)) +
        (Real.log (m ^ k) / t + 2 * R ^ 2 * (b * T) * t)) +
      b / (2 * Q) * ((64 * R ^ 2) ^ 2 * (2 ^ 2 * (2 ^ 2 + (1 + 2 * ((N : ℝ) + m)) ^ 2))) := by
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  have hNe : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
  -- the cover of the ball
  let D (j : Fin k → Fin m) : Set (EuclideanSpace ℝ (Fin m)) :=
    {z | ‖z‖ ^ 2 ≤ T ∧ ∀ a ∉ Finset.univ.image j, |z a| ≤ δ * √N}
  have hDm (j : Fin k → Fin m) : MeasurableSet (D j) := measurableSet_ballOutside _ _ _
  have hD (j : Fin k → Fin m) : ∀ z ∈ D j, ‖z‖ ^ 2 ≤ T := fun z hz => hz.1
  have hcov (z : EuclideanSpace ℝ (Fin m)) (hz : ‖z‖ ^ 2 ≤ T) : ∃ j, z ∈ D j :=
    (exists_forall_notMem_image_abs_le (by positivity) (hz.trans hk)).imp fun j hj => ⟨hz, hj⟩
  have hρ2 (k : Fin m × Fin N) : MemLp id 2 (ρ k) :=
    .of_bound aestronglyMeasurable_id R ((hR k).mono fun y hy => hy)
  have hγ2 : MemLp id 2 (gaussianReal 0 1) := IsGaussian.memLp_id _ 2 (by simp)
  refine integral_log_sum_exp_sq_le_of_cover hb hDm hR0 h0 hR hQ hT hD hcov ?_
  have key := integral_log_sum_integral_exp_add_sum_mul_le_of_piecewise
    (η := signGaussian[N, m]) (w := fun _ _ => 0) (W := 0) (φ := fun j => coef[b, N, D j])
    (A := fun j => {k : Fin m × Fin N | k.1 ∈ Finset.univ.image j}) (c := √b * δ) (s := b * T)
    (μ := ρ) (ν := fun _ => gaussianReal 0 1) (m := 1) (B := B) (D := Real.log 2 + P) hR
    (fun k => by simp [h0 k]) (fun k => by rw [h1 k, integral_sq_gaussianReal_zero_one])
    (fun k => (hγ2.integrable one_le_two).abs)
    (fun k => integrable_abs_pow_three_mul_exp_gaussianReal (by positivity)) (fun k => ?_)
    (fun k => (integrable_and_integral_abs_le_sqrt aestronglyMeasurable_id (hρ2 k).integrable_sq
      (h1 k).le).2.trans_eq Real.sqrt_one)
    (fun k => (integrable_and_integral_abs_le_sqrt aestronglyMeasurable_id hγ2.integrable_sq
      integral_sq_gaussianReal_zero_one.le).2.trans_eq Real.sqrt_one)
    (fun j => measurable_const) (fun j a => by simp) (fun j => measurable_coef (hDm j))
    (fun j => sum_sq_coef_le hb hT0 (hD j)) (by positivity)
    (fun j l hl p => abs_coef_ballOutside_le hN hδ _ hl p) (fun j => ?_) ht0 ht1
  · simpa only [zero_add, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using key
  · refine le_trans (add_le_add_left ?_ _) hB
    refine (integral_mono_of_nonneg (ae_of_all _ fun y => by positivity) (integrable_const
      (R ^ 3 * Real.exp (2 * (√b * δ) * R))) ((hR k).mono fun y hy => ?_)).trans_eq (by simp)
    beta_reduce
    gcongr
  · simp only [zero_add]
    exact (integral_integral_log_integral_exp_piecewise_le hb hT0 (hDm j) (hD j) hρ2 _).trans
      (add_le_add_right (hP _ (Finset.card_image_le.trans_eq (by simp))) _)

/-- The bound per spin when the number of patterns is at most `a N`. -/
private theorem inv_mul_integral_log_sum_exp_sq_le (hb : 0 ≤ b) (hN : N ≠ 0) [Nonempty (Fin m)]
    {ρ : Fin m × Fin N → Measure ℝ} [∀ k, IsProbabilityMeasure (ρ k)] {R : ℝ} (hR0 : 0 < R)
    (h0 : ∀ k, ∫ y, y ∂ρ k = 0) (h1 : ∀ k, ∫ y, y ^ 2 ∂ρ k = 1) (hR : ∀ k, ∀ᵐ y ∂ρ k, |y| ≤ R)
    {a L Λ δ B P : ℝ} {k : ℕ} (ha : (m : ℝ) ≤ a * N) (hΛ : 0 < Λ) (hL : L = 4 * (a + b * Λ))
    (hδ : 0 ≤ δ) (hk : L ≤ (k + 1) * δ ^ 2)
    (hB : R ^ 3 * Real.exp (2 * (√b * δ) * R) +
      ∫ y, |y| ^ 3 * Real.exp (2 * (√b * δ) * |y|) ∂gaussianReal 0 1 ≤ B)
    (hP : ∀ S : Finset (Fin m), S.card ≤ k → ∫ x : Fin m × Fin N → ℝ, ∫ g : Fin m × Fin N → ℝ,
      Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
        ∑ a ∈ S, b / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2 +
          ∑ a, b / 2 * patternField[N, σ, fun i => g (a, i)] ^ 2))
      ∂(Measure.pi fun _ => gaussianReal 0 1) ∂Measure.pi ρ ≤ N * P)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (N : ℝ)⁻¹ * ∫ x : Fin m × Fin N → ℝ, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ a, b / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2)) ∂Measure.pi ρ ≤
      P + Real.exp (2 * (√b * δ)) * B * (√b * δ * (b * L)) + 2 * R ^ 2 * (b * L) * t +
        b / (2 * Λ) * ((64 * R ^ 2) ^ 2 * (4 * (4 + (3 + 2 * a) ^ 2))) +
        (2 * Real.log 2 / N + k / t * (Real.log (a * N + 0) / N)) := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hN)
  have hN0 : (0 : ℝ) < N := by linarith
  have hm : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (Fin.pos_iff_nonempty.2 inferInstance)
  have h := integral_log_sum_exp_sq_le (T := L * N) (Q := Λ * N) hb hN hR0 h0 h1 hR
    (by positivity) (by rw [hL]; linarith) hδ (by
      rw [mul_pow, Real.sq_sqrt N.cast_nonneg, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hk N.cast_nonneg) hB hP ht0 ht1
  have hlog : Real.log m ≤ Real.log (a * N + 0) :=
    Real.log_le_log (by linarith) (by rwa [add_zero])
  have hsq : (2 ^ 2 * (2 ^ 2 + (1 + 2 * ((N : ℝ) + m)) ^ 2)) ≤
      4 * (4 + (3 + 2 * a) ^ 2) * N ^ 2 := by
    have h2 : 1 + 2 * ((N : ℝ) + m) ≤ (3 + 2 * a) * N := by linarith
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    have h4 : 1 ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
    rw [mul_pow] at h3
    linarith
  refine (mul_le_mul_of_nonneg_left (h.trans (add_le_add (add_le_add_right (add_le_add_right
    (add_le_add_left (div_le_div_of_nonneg_right ((Real.log_pow _ _).trans_le
      (mul_le_mul_of_nonneg_left hlog k.cast_nonneg)) ht0.le) _) _) _)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity))
        (by positivity)))) (inv_nonneg.2 hN0.le)).trans_eq ?_
  field_simp
  ring

/-- The bound per spin for the iterated product of the laws of the entries. -/
private theorem inv_mul_integral_perceptronFreeEnergy_half_mul_sq_le (hb : 0 ≤ b) (hN : N ≠ 0)
    [Nonempty (Fin m)] {ρ : Fin m → Fin N → Measure ℝ} [∀ a i, IsProbabilityMeasure (ρ a i)]
    {R : ℝ} (hR0 : 0 < R) (h0 : ∀ a i, ∫ y, y ∂ρ a i = 0) (h1 : ∀ a i, ∫ y, y ^ 2 ∂ρ a i = 1)
    (hR : ∀ a i, ∀ᵐ y ∂ρ a i, |y| ≤ R)
    {a L Λ δ B P : ℝ} {k : ℕ} (ha : (m : ℝ) ≤ a * N) (hΛ : 0 < Λ) (hL : L = 4 * (a + b * Λ))
    (hδ : 0 ≤ δ) (hk : L ≤ (k + 1) * δ ^ 2)
    (hB : R ^ 3 * Real.exp (2 * (√b * δ) * R) +
      ∫ y, |y| ^ 3 * Real.exp (2 * (√b * δ) * |y|) ∂gaussianReal 0 1 ≤ B)
    (hP : ∀ S : Finset (Fin m), S.card ≤ k → ∫ x : Fin m → Fin N → ℝ, (N : ℝ)⁻¹ * ∫ g,
      Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (∑ a ∈ S, b / 2 *
        patternField[N, σ, x a] ^ 2 + ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N]
      ∂(Measure.pi fun a => Measure.pi (ρ a)) ≤ P) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
        ∂(Measure.pi fun a => Measure.pi (ρ a)) ≤
      P + Real.exp (2 * (√b * δ)) * B * (√b * δ * (b * L)) + 2 * R ^ 2 * (b * L) * t +
        b / (2 * Λ) * ((64 * R ^ 2) ^ 2 * (4 * (4 + (3 + 2 * a) ^ 2))) +
        (2 * Real.log 2 / N + k / t * (Real.log (a * N + 0) / N)) := by
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hmp := measurePreserving_curry_symm ρ
  have hmγ := measurePreserving_curry_symm fun (_ : Fin m) (_ : Fin N) => gaussianReal 0 1
  have h := inv_mul_integral_log_sum_exp_sq_le (ρ := fun p => ρ p.1 p.2) hb hN hR0
    (fun p => h0 p.1 p.2) (fun p => h1 p.1 p.2) (fun p => hR p.1 p.2) ha hΛ hL hδ hk hB
    (P := P) (fun S hS => ?_) ht0 ht1
  · rw [← hmp.integral_comp'] at h
    exact h
  · have h2 := hP S hS
    rw [integral_const_mul, inv_mul_le_iff₀ hN1] at h2
    refine le_trans (le_of_eq ?_) h2
    rw [← hmp.integral_comp']
    refine integral_congr_ae (.of_forall fun x => ?_)
    beta_reduce
    rw [← hmγ.integral_comp']
    rfl

/-- **The free energy of the Hopfield model with bounded entries: the upper bound.** Let `b ≥ 0`,
let `P` be the limit as `K → ∞` of the suprema over `s ∈ (-1, 1)` of the variational value at the
overlap `s` for the activation `min (b y² / 2) K`, plus `b s² / 2`, and let `M N / N → α > 0`. For
every `R` and every `ε > 0` there is an `N₀` such that for all `N ≥ N₀` and all independent entries
of the patterns with mean `0`, variance `1` and values in `[-R, R]`, the mean free energy per spin
is at most `P + ε`. The number `N₀` does not depend on the laws of the entries. -/
theorem eventually_forall_integral_perceptronFreeEnergy_half_mul_sq_le {α : ℝ} {M : ℕ → ℕ}
    (hb : 0 ≤ b) {P : ℝ}
    (hP : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + b / 2 * (s : ℝ) ^ 2)) atTop (𝓝 P)) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (ρ : Fin (M N) → Fin N → Measure ℝ) [∀ a i, IsProbabilityMeasure (ρ a i)],
      (∀ a i, ∫ y, y ∂ρ a i = 0) → (∀ a i, ∫ y, y ^ 2 ∂ρ a i = 1) →
      (∀ a i, ∀ᵐ y ∂ρ a i, |y| ≤ R) →
      (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
        ∂(Measure.pi fun a => Measure.pi (ρ a)) ≤ P + ε := by
  -- the constants
  obtain ⟨r, hrR, hr0⟩ : ∃ r, R ≤ r ∧ 0 < r := ⟨max R 1, le_max_left _ _, by positivity⟩
  set C := (64 * r ^ 2) ^ 2 * (4 * (4 + (3 + 2 * (α + 1)) ^ 2)) with hC
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨Λ, hΛ, hΛε⟩ : ∃ Λ : ℝ, 0 < Λ ∧ b / (2 * Λ) * C ≤ ε / 5 := by
    refine ⟨5 * (b * C) / ε + 1, by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h : ε * (5 * (b * C) / ε) = 5 * (b * C) := mul_div_cancel₀ _ hε.ne'
    have h2 : 0 ≤ b * C := by positivity
    linarith
  set L := 4 * (α + 1 + b * Λ) with hL
  have hL0 : 0 < L := by positivity
  set B := r ^ 3 * Real.exp (2 * √b * r) +
    ∫ y, |y| ^ 3 * Real.exp (2 * √b * |y|) ∂gaussianReal 0 1 with hB
  have hB0 : 0 ≤ B := add_nonneg (by positivity) (integral_nonneg fun y => by positivity)
  obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      Real.exp (2 * √b) * B * (√b * (b * L)) * δ ≤ ε / 5 :=
    exists_pos_le_one_mul_le (by positivity) (by positivity)
  obtain ⟨t, ht0, ht1, htε⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 2 * r ^ 2 * (b * L) * t ≤ ε / 5 :=
    exists_pos_le_one_mul_le (by positivity) (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_ge (L / δ ^ 2)
  have hk' : L ≤ (k + 1) * δ ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hk
    linarith [sq_nonneg δ]
  have hlim : Tendsto (fun N : ℕ => 2 * Real.log 2 / N +
      k / t * (Real.log ((α + 1) * N + 0) / N)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.log 2)).add
      ((tendsto_log_mul_natCast_add_div_natCast (by positivity : 0 < α + 1) 0).const_mul (k / t))
  have hbδ : √b * δ ≤ √b := mul_le_of_le_one_right (Real.sqrt_nonneg _) hδ1
  have hBδ := add_le_add (by gcongr : r ^ 3 * Real.exp (2 * (√b * δ) * r) ≤
    r ^ 3 * Real.exp (2 * √b * r)) (integral_abs_pow_three_mul_exp_mono (by positivity) hbδ)
  filter_upwards [eventually_forall_integral_integral_log_sum_exp_add_sum_sq_le hb hP hα hM k r
    (by positivity : 0 < ε / 5), hM.eventually_le_const (lt_add_one α),
    hlim.eventually_le_const (by positivity : 0 < ε / 5), eventually_ne_atTop 0,
    (tendsto_id.atTop_of_tendsto_natCast_div hα hM).eventually_ge_atTop 1]
    with N hPN hMN hN hN0 hM1 ρ hρ h0 h1 hR
  have hne : Nonempty (Fin (M N)) := ⟨⟨0, hM1⟩⟩
  have hRr (a : Fin (M N)) (i : Fin N) : ∀ᵐ y ∂ρ a i, |y| ≤ r :=
    (hR a i).mono fun y hy => hy.trans hrR
  have h := inv_mul_integral_perceptronFreeEnergy_half_mul_sq_le (t := t) hb hN0 hr0 h0 h1 hRr
    ((div_le_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0))).1 hMN) hΛ hL hδ0.le hk' hBδ
    (hPN ρ h0 h1 hRr) ht0 ht1
  have h2 : Real.exp (2 * (√b * δ)) * B * (√b * δ * (b * L)) ≤
      Real.exp (2 * √b) * B * (√b * (b * L)) * δ := by
    calc _ = Real.exp (2 * (√b * δ)) * (B * (√b * (b * L)) * δ) := by ring
      _ ≤ Real.exp (2 * √b) * (B * (√b * (b * L)) * δ) := by gcongr
      _ = _ := by ring
  linarith

/-! ### The limit -/

/-- **The free energy of the Hopfield model with bounded entries and one pattern of signs.** Let
`b ≥ 0` and `P` be as in `eventually_forall_integral_perceptronFreeEnergy_half_mul_sq_le`, and let
`M N / N → α > 0`. Let the entries of the patterns be independent with mean `0`, variance `1` and
values in `[-R, R]`, and let the entries of the first pattern be `±1`. The laws may depend on the
entry and on `N`. Then the mean free energy per spin converges to `P`. -/
theorem tendsto_integral_perceptronFreeEnergy_half_mul_sq_of_abs_le {α : ℝ} {M : ℕ → ℕ}
    (hb : 0 ≤ b) {P : ℝ}
    (hP : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + b / 2 * (s : ℝ) ^ 2)) atTop (𝓝 P)) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {R : ℝ} {μ : ∀ N, ℕ → Fin N → Measure ℝ}
    [∀ N a i, IsProbabilityMeasure (μ N a i)] (h0 : ∀ N a i, ∫ y, y ∂μ N a i = 0)
    (h1 : ∀ N a i, ∫ y, y ^ 2 ∂μ N a i = 1) (hR : ∀ N a i, ∀ᵐ y ∂μ N a i, |y| ≤ R)
    (hs : ∀ N i, ∀ᵐ y ∂μ N 0 i, |y| = 1) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi fun i : Fin N => μ N a i)) atTop (𝓝 P) := by
  have hR3 (N a : ℕ) (i : Fin N) : ∀ᵐ y ∂μ N a i, |y| ^ 3 ≤ R ^ 3 :=
    (hR N a i).mono fun y hy => pow_le_pow_left₀ (abs_nonneg y) hy 3
  have h3 (N a : ℕ) (i : Fin N) : Integrable (fun y => |y| ^ 3) (μ N a i) :=
    .of_bound (by fun_prop) (R ^ 3) ((hR3 N a i).mono fun y hy => by simpa using hy)
  have hκ (N a : ℕ) (i : Fin N) : ∫ y, |y| ^ 3 ∂μ N a i ≤ R ^ 3 :=
    (integral_mono_ae (h3 N a i) (integrable_const _) (hR3 N a i)).trans_eq (by simp)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_sub_le_integral_perceptronFreeEnergy_half_mul_sq hb hP h3 hκ h0 h1 hs
      hα hM (half_pos (sub_pos.2 ha))] with N hN
    linarith
  · filter_upwards [eventually_forall_integral_perceptronFreeEnergy_half_mul_sq_le hb hP hα hM R
      (half_pos (sub_pos.2 ha))] with N hN
    linarith [hN (fun a i => μ N a i) (fun a i => h0 N a i) (fun a i => h1 N a i)
      fun a i => hR N a i]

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
  obtain ⟨c, hc, hs⟩ := exists_hasSubgaussianMGF_eval_pi (ρ := fun p : Fin m × Fin N => ρ p.1 p.2)
    hR0 (fun p => h0 p.1 p.2) fun p => hR p.1 p.2
  obtain ⟨h1, h2, -⟩ := iIndepFun.memLp_and_integral_l2_opNorm_le
    (A := fun x : Fin m × Fin N → ℝ => Matrix.of fun a i => x (a, i))
    (iIndepFun_pi (μ := fun p : Fin m × Fin N => ρ p.1 p.2) (X := fun _ => id)
      fun _ => aemeasurable_id) fun a i => hs (a, i)
  have hW (σ : Fin N → ℤˣ) : ∑ i, (√b * ((√N)⁻¹ * ((σ i : ℤ) : ℝ))) ^ 2 ≤ b := by
    simp only [mul_pow √b, Real.sq_sqrt hb, ← Finset.mul_sum]
    exact mul_le_of_le_one_right hb (sum_sq_inv_sqrt_mul_units_le_one (by simp) σ)
  obtain ⟨h3, h4⟩ := memLp_and_variance_log_integral_exp_quadratic_le
    (η := uniformOn (univ : Set (Fin N → ℤˣ))) (w := fun _ => 0) (A := 0) (W := b)
    (v := fun σ i => √b * ((√N)⁻¹ * ((σ i : ℤ) : ℝ))) measurable_const (fun _ => by simp)
    (fun _ => measurable_of_finite _) hW (fun p => hR p.1 p.2) h1.integrable_sq
  set F : (Fin m × Fin N → ℝ) → ℝ := fun x => Real.log (∫ σ, Real.exp (0 +
    (∑ a, (∑ i, x (a, i) * (√b * ((√N)⁻¹ * ((σ i : ℤ) : ℝ)))) ^ 2) / 2)
      ∂uniformOn (univ : Set (Fin N → ℤˣ))) with hF
  have he : perceptronFreeEnergy (fun y => b / 2 * y ^ 2) =
      fun x : Fin m → Fin N → ℝ => F ((MeasurableEquiv.curry (Fin m) (Fin N) ℝ).symm x) := by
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
  rw [he]
  refine ⟨h3.comp_measurePreserving hmp, ?_⟩
  rw [hmp.variance_fun_comp h3.aestronglyMeasurable.aemeasurable]
  refine h4.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
  rw [hc, Fintype.card_fin, Fintype.card_fin]
  ring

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

/-- **The free energy of the Hopfield model with random signs, at every temperature and load**
(Ali, Boursier, Chen, Ho, Issa and Mourrat, Corollary 1.5). Let `b > 0` and `α > 0`. The free energy
per spin of the Hopfield model with Gaussian patterns in the uniform field `h` has a limit `Q h`.
For patterns of independent random signs without a field, the free energy per spin converges in
`L¹`, and therefore in mean, to the supremum of `Q h - h² / (2 b)` over `h ∈ [-b, b]`. -/
theorem exists_tendsto_integral_rademacher_isLUB (hb : 0 < b) {α : ℝ} (hα : 0 < α) :
    ∃ (Q : ℝ → ℝ) (P : ℝ), IsLUB ((fun h => Q h - h ^ 2 / (2 * b)) '' Icc (-b) b) P ∧
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        (∀ h : ℝ, Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ *
          ∑ σ : Fin N → ℤˣ, Real.exp (h * ∑ i, ((σ i : ℤ) : ℝ) +
            ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)) - Q h| ∂patternLaw[M N, N]) atTop (𝓝 0)) ∧
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x - P|
          ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => rademacherMeasure))
          atTop (𝓝 0) := by
  choose Q hQ hlim using fun h : ℝ =>
    exists_tendsto_integral_abs_log_sum_exp_add_uniform_field_half_mul_sq_sub b h hα
  obtain ⟨P, hP, -⟩ := exists_tendsto_integral_abs_log_sum_exp_add_overlap_half_mul_sq_sub
    (e := fun s => b / 2 * s ^ 2) b hα (by fun_prop)
  obtain ⟨-, h2, h3⟩ := moments_rademacherMeasure
  have hs : ∀ᵐ y ∂rademacherMeasure, |y| = 1 :=
    ae_eq_one_or_eq_neg_one_rademacherMeasure.mono fun _ hy => (abs_eq zero_le_one).2 hy
  exact ⟨Q, P, isLUB_image_sub_sq_div_iSup_teacherParisiValue hb hα.le hP hQ, fun M hM =>
    ⟨fun h => hlim h M hM, tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_sub_of_abs_le hb.le
      hP hα hM (μ := fun _ _ _ => rademacherMeasure) (fun _ _ _ => h2) (fun _ _ _ => h3)
      (fun _ _ _ => hs.mono fun _ hy => hy.le) fun _ _ => hs⟩⟩

end SpinGlasses
