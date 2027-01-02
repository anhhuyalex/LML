/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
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
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldCondensedPattern
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldLinearForm
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldRetainedPatterns
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticTruncation
import TauCeti.MeasureTheory.Function.Lp.Pi

/-!
# The limit of the free energy of the Hopfield model with random signs

The energy of the Hopfield model is `∑ₐ b (N^{-1/2} σ · xₐ)² / 2` with `M N` independent patterns
`xₐ` and `M N / N → α > 0`. This file proves an upper bound for the free energy per spin for
patterns with independent bounded entries, which agrees with the lower bound of
`HopfieldCondensedPattern.lean` if one pattern has the entries `±1`. So for random signs the limit
of the mean exists at every temperature and every load; `HopfieldFreeEnergyConcentration.lean`
proves convergence in `L¹` and almost surely. It is the limit `P` for Gaussian patterns with the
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

open HopfieldLinear
open scoped IsingPerturbation

variable {b T : ℝ} {N m : ℕ}

/-! ### The bound for a finite number of spins -/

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
  have hpow := integrable_and_integral_l2_opNorm_pow_four_le_of_abs_le hR0 h0 hR
  rw [Fintype.card_fin, Fintype.card_fin] at hpow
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
  -- the cover of the ball
  let D (j : Fin k → Fin m) : Set (EuclideanSpace ℝ (Fin m)) :=
    {z | ‖z‖ ^ 2 ≤ T ∧ ∀ a ∉ Finset.univ.image j, |z a| ≤ δ * √N}
  have hDm (j : Fin k → Fin m) : MeasurableSet (D j) := measurableSet_ballOutside _ _ _
  have hD (j : Fin k → Fin m) : ∀ z ∈ D j, ‖z‖ ^ 2 ≤ T := fun z hz => hz.1
  have hcov (z : EuclideanSpace ℝ (Fin m)) (hz : ‖z‖ ^ 2 ≤ T) : ∃ j, z ∈ D j :=
    (exists_forall_notMem_image_abs_le (by positivity) (hz.trans hk)).imp fun j hj => ⟨hz, hj⟩
  refine integral_log_sum_exp_sq_le_of_cover hb hDm hR0 h0 hR hQ hT hD hcov ?_
  exact integral_log_sum_linear_le hb hN hT0 h0 h1 hR hδ hB hP ht0 ht1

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

/-- **Finitely many patterns keep their law.** Let `b ≥ 0` and `M N / N → α > 0`. For every `R` and
every `ε > 0` there is a `k` such that for all large `N` and all independent entries of the patterns
with mean `0`, variance `1` and values in `[-R, R]` the following holds. Let `P` be a bound for the
mean free energy per spin of the models with `M N` Gaussian patterns and the patterns of a set `S`,
for all `S` with at most `k` elements. Then the mean free energy per spin of the model with the
given patterns is at most `P + ε`. Neither `k` nor `N` depends on the laws of the entries or on
`P`. -/
theorem exists_eventually_integral_perceptronFreeEnergy_half_mul_sq_le_of_retained {α : ℝ}
    {M : ℕ → ℕ} (hb : 0 ≤ b) (hα : 0 < α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (ρ : Fin (M N) → Fin N → Measure ℝ)
      [∀ a i, IsProbabilityMeasure (ρ a i)], (∀ a i, ∫ y, y ∂ρ a i = 0) →
      (∀ a i, ∫ y, y ^ 2 ∂ρ a i = 1) → (∀ a i, ∀ᵐ y ∂ρ a i, |y| ≤ R) → ∀ P : ℝ,
      (∀ S : Finset (Fin (M N)), S.card ≤ k → ∫ x : Fin (M N) → Fin N → ℝ, (N : ℝ)⁻¹ * ∫ g,
        Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (∑ a ∈ S, b / 2 *
          patternField[N, σ, x a] ^ 2 + ∑ a, b / 2 * patternField[N, σ, g a] ^ 2))
          ∂patternLaw[M N, N] ∂(Measure.pi fun a => Measure.pi (ρ a)) ≤ P) →
      (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
        ∂(Measure.pi fun a => Measure.pi (ρ a)) ≤ P + ε := by
  -- the constants
  obtain ⟨r, hrR, hr0⟩ : ∃ r, R ≤ r ∧ 0 < r := ⟨max R 1, le_max_left _ _, by positivity⟩
  set C := (64 * r ^ 2) ^ 2 * (4 * (4 + (3 + 2 * (α + 1)) ^ 2)) with hC
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨Λ, hΛ, hΛε⟩ : ∃ Λ : ℝ, 0 < Λ ∧ b / (2 * Λ) * C ≤ ε / 4 := by
    refine ⟨4 * (b * C) / ε + 1, by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h : ε * (4 * (b * C) / ε) = 4 * (b * C) := mul_div_cancel₀ _ hε.ne'
    have h2 : 0 ≤ b * C := by positivity
    linarith
  set L := 4 * (α + 1 + b * Λ) with hL
  have hL0 : 0 < L := by positivity
  set B := r ^ 3 * Real.exp (2 * √b * r) +
    ∫ y, |y| ^ 3 * Real.exp (2 * √b * |y|) ∂gaussianReal 0 1 with hB
  have hB0 : 0 ≤ B := add_nonneg (by positivity) (integral_nonneg fun y => by positivity)
  obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      Real.exp (2 * √b) * B * (√b * (b * L)) * δ ≤ ε / 4 :=
    exists_pos_le_one_mul_le (by positivity) (by positivity)
  obtain ⟨t, ht0, ht1, htε⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 2 * r ^ 2 * (b * L) * t ≤ ε / 4 :=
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
  refine ⟨k, ?_⟩
  filter_upwards [hM.eventually_le_const (lt_add_one α),
    hlim.eventually_le_const (by positivity : 0 < ε / 4), eventually_ne_atTop 0,
    (tendsto_id.atTop_of_tendsto_natCast_div hα hM).eventually_ge_atTop 1]
    with N hMN hN hN0 hM1 ρ hρ h0 h1 hR P hPN
  have hne : Nonempty (Fin (M N)) := ⟨⟨0, hM1⟩⟩
  have hRr (a : Fin (M N)) (i : Fin N) : ∀ᵐ y ∂ρ a i, |y| ≤ r :=
    (hR a i).mono fun y hy => hy.trans hrR
  have h := inv_mul_integral_perceptronFreeEnergy_half_mul_sq_le (t := t) hb hN0 hr0 h0 h1 hRr
    ((div_le_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0))).1 hMN) hΛ hL hδ0.le hk' hBδ
    hPN ht0 ht1
  have h2 : Real.exp (2 * (√b * δ)) * B * (√b * δ * (b * L)) ≤
      Real.exp (2 * √b) * B * (√b * (b * L)) * δ := by
    calc _ = Real.exp (2 * (√b * δ)) * (B * (√b * (b * L)) * δ) := by ring
      _ ≤ Real.exp (2 * √b) * (B * (√b * (b * L)) * δ) := by gcongr
      _ = _ := by ring
  linarith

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
  obtain ⟨k, hk⟩ := exists_eventually_integral_perceptronFreeEnergy_half_mul_sq_le_of_retained hb
    hα hM R (half_pos hε)
  filter_upwards [hk, eventually_forall_integral_integral_log_sum_exp_add_sum_sq_le hb hP hα hM k R
    (half_pos hε)] with N h1 h2 ρ _ h0 hv hR
  linarith [h1 ρ h0 hv hR _ (h2 ρ h0 hv hR)]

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
  have hm (N a : ℕ) (i : Fin N) := integrable_and_integral_norm_pow_le_of_ae_norm_le
    (f := fun y : ℝ => y) (ν := μ N a i) (by fun_prop) (hR N a i) 3
  simp only [Real.norm_eq_abs] at hm
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_sub_le_integral_perceptronFreeEnergy_half_mul_sq hb hP
      (hm · · · |>.1) (hm · · · |>.2) h0 h1 hs hα hM (half_pos (sub_pos.2 ha))] with N hN
    linarith
  · filter_upwards [eventually_forall_integral_perceptronFreeEnergy_half_mul_sq_le hb hP hα hM R
      (half_pos (sub_pos.2 ha))] with N hN
    linarith [hN (fun a i => μ N a i) (fun a i => h0 N a i) (fun a i => h1 N a i)
      fun a i => hR N a i]

end SpinGlasses
