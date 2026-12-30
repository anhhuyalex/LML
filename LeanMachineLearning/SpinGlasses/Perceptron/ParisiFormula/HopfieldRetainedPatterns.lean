/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Normed.UnitBallNet
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentEnergyConcentration
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.GramDeviation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldCondensedPattern
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticTruncation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VectorOverlapUpperBound

/-!
# The Hopfield model with Gaussian patterns and finitely many given patterns

The energy of a configuration `σ` is `b / 2` times the sum of the squares of the fields of `M N`
Gaussian patterns, with `M N / N → α > 0`, plus the same expression for finitely many additional
patterns `x a`. The limit `P` of the free energy of the Gaussian model is the limit as `K → ∞` of
suprema over `s` of a variational value plus `b s² / 2`: one Gaussian pattern may have an overlap
`s` of order one. This file proves that finitely many additional patterns do not increase the limit,
if they are nearly orthogonal.

* The energy of the additional patterns is `N b / 2` times the squared norm of the vector `m` of the
  overlaps with them. If they are nearly orthogonal, then `m` is in a ball of radius about `1`, and
  `|m|²` is, up to a small error, the largest of finitely many squares `(∑ a, y a m a)²` with
  `|y| ≤ 1`. Each of these is the square of the overlap with the one vector `∑ a, y a x a`.
* For one vector the bound of `VectorOverlapUpperBound.lean` holds, and the maximum over finitely
  many vectors does not change the limit.
* Finitely many random patterns with independent entries are nearly orthogonal: the second moment of
  the deviation of their Gram matrix is of order `N`, which is small compared with `N²`.

The threshold for `N` depends neither on the laws of the entries nor on the choice of the additional
patterns. So the bound can be used in a comparison in which the patterns with a large overlap keep
their law, and all others are replaced by Gaussian patterns.

## Main results

* `SpinGlasses.eventually_forall_integral_log_sum_exp_add_sum_sq_le`: given nearly orthogonal
  patterns.
* `SpinGlasses.eventually_forall_integral_integral_log_sum_exp_add_sum_sq_le`: random patterns with
  independent bounded entries.

## References

* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306: the free energy of the Hopfield model. No source was found for
  these two statements.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {f : ℝ → ℝ} {b α : ℝ} {M : ℕ → ℕ}

/-- The theorem for an energy of the overlap with a vector, for one activation function and without
the types of the patterns. -/
private theorem eventually_forall_integral_log_sum_exp_add_vector_overlap_le_of_bounded
    (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) {B : ℝ} (hB : ∀ s ∈ Ioo (-1 : ℝ) 1,
      teacherParisiValue (Measure.dirac ()) (fun _ _ y => f y) α s + g s ≤ B) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ v : Fin N → ℝ, ∑ i, v i ^ 2 ≤ N →
      (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (N * g ((N : ℝ)⁻¹ * ∑ i, v i * ((σ i : ℤ) : ℝ)) +
          ∑ a, f patternField[N, σ, x a])) ∂patternLaw[M N, N] ≤ B + η := by
  filter_upwards [eventually_forall_integral_log_sum_exp_add_vector_overlap_le
    (ν := Measure.dirac ()) (f := fun _ : Unit => f) (hf.comp measurable_snd) (fun _ => hC) hα hM hg
    hB hη] with N hN v hv
  refine le_of_eq_of_le (congrArg _ ?_) (hN v hv)
  exact ((measurePreserving_snd_pi_prod (ν := Measure.dirac ()) (M := M N) fun _ =>
    Measure.pi fun _ : Fin N => gaussianReal 0 1).integral_comp_of_aestronglyMeasurable
      (g := fun x => Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (N * g ((N : ℝ)⁻¹ * ∑ i, v i * ((σ i : ℤ) : ℝ)) +
          ∑ a, f patternField[N, σ, x a])))
      (Measurable.aestronglyMeasurable (by fun_prop))).symm

variable {ι : Type*} [Fintype ι]

/-- A finite set of vectors `y` of norm at most `1` such that `∑ a, m a ^ 2` is at most
`(∑ a, y a * m a) ^ 2 + δ` for one of them, for every vector `m` with `∑ a, m a ^ 2 ≤ R`. -/
private theorem exists_finset_sum_sq_le_sq_sum_mul_add {R δ : ℝ} (hδ : 0 < δ) :
    ∃ T : Finset (EuclideanSpace ℝ ι), (∀ y ∈ T, ∑ a, y a ^ 2 ≤ 1) ∧
      ∀ m : ι → ℝ, ∑ a, m a ^ 2 ≤ R → ∃ y ∈ T, ∑ a, m a ^ 2 ≤ (∑ a, y a * m a) ^ 2 + δ := by
  obtain ⟨T, h1, hT⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ ι)
    √R).exists_finset_norm_sq_le_inner_sq_add hδ
  refine ⟨T, fun y hy => ?_, fun m hm => ?_⟩
  · rw [← EuclideanSpace.real_norm_sq_eq]
    exact pow_le_one₀ (norm_nonneg _) (h1 y hy)
  · obtain ⟨y, hy, h⟩ := hT (WithLp.toLp 2 m) (mem_closedBall_zero_iff.2
      (Real.le_sqrt_of_sq_le (by simpa only [EuclideanSpace.real_norm_sq_eq] using hm)))
    refine ⟨y, hy, ?_⟩
    simpa only [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, mul_comm] using h

/-- The square of the field in terms of the sum `∑ i, y i σ i`. -/
private theorem patternField_sq_eq (N : ℕ) (σ : Fin N → ℤˣ) (y : Fin N → ℝ) :
    patternField[N, σ, y] ^ 2 = (N : ℝ)⁻¹ * (∑ i, y i * ((σ i : ℤ) : ℝ)) ^ 2 := by
  simp only [dotProduct, mul_assoc, ← Finset.mul_sum, mul_pow, inv_pow,
    Real.sq_sqrt N.cast_nonneg, mul_comm (y _)]

/-- The overlaps of a configuration with linear combinations of the given patterns. -/
private theorem inv_mul_sum_sum_mul_div_mul {N : ℕ} (x : ι → Fin N → ℝ) (σ : Fin N → ℤˣ) (y : ι → ℝ)
    (r : ℝ) : (N : ℝ)⁻¹ * ∑ i, (∑ a, y a * x a i) / r * ((σ i : ℤ) : ℝ) =
      (∑ a, y a * ((N : ℝ)⁻¹ * ∑ i, x a i * ((σ i : ℤ) : ℝ))) / r := by
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← mul_div_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc, mul_left_comm]

/-- If all combinations of the given patterns with coefficients of norm at most `1` have the squared
norm at most `r N`, then the sum of the squares of the overlaps with them is at most `r`. -/
private theorem sum_sq_overlap_le {N : ℕ} (hN : N ≠ 0) {x : ι → Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    (hx : ∀ y : ι → ℝ, ∑ a, y a ^ 2 ≤ 1 → ∑ i, (∑ a, y a * x a i) ^ 2 ≤ r * N)
    (σ : Fin N → ℤˣ) : ∑ a, ((N : ℝ)⁻¹ * ∑ i, x a i * ((σ i : ℤ) : ℝ)) ^ 2 ≤ r := by
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set m : ι → ℝ := fun a => (N : ℝ)⁻¹ * ∑ i, x a i * ((σ i : ℤ) : ℝ) with hm
  have hS : 0 ≤ ∑ a, m a ^ 2 := by positivity
  have h1 := Int.abs_sum_mul_units_cast_le (c := (N : ℝ)) (by simp)
    (v := fun i => (∑ a, m a / √(∑ a, m a ^ 2) * x a i) / √r) (by
      simp only [div_pow _ (√r), ← Finset.sum_div, Real.sq_sqrt hr.le]
      refine (div_le_iff₀' hr).2 (hx _ ?_)
      simp only [div_pow, ← Finset.sum_div, Real.sq_sqrt hS]
      exact div_self_le_one _) σ
  have h2 := inv_mul_sum_sum_mul_div_mul x σ (fun a => m a / √(∑ a, m a ^ 2)) √r
  have h3 : ∑ a, m a / √(∑ a, m a ^ 2) * m a = √(∑ a, m a ^ 2) := by
    simp only [div_mul_eq_mul_div, ← sq, ← Finset.sum_div, Real.div_sqrt]
  rw [h3, inv_mul_eq_iff_eq_mul₀ hN1.ne'] at h2
  rw [h2, abs_of_nonneg (by positivity)] at h1
  have h4 := (div_le_one (Real.sqrt_pos.2 hr)).1 (le_of_mul_le_mul_left
    (h1.trans_eq (mul_one _).symm) hN1)
  exact (Real.sqrt_le_sqrt_iff hr.le).1 h4

/-- The theorem for the activation `min (b y² / 2) K`. -/
private theorem eventually_forall_integral_log_sum_exp_add_sum_sq_le_of_min (hb : 0 ≤ b) {P : ℝ}
    (hP : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + b / 2 * (s : ℝ) ^ 2)) atTop (𝓝 P)) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (K : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ι → Fin N → ℝ,
      (∀ y : ι → ℝ, ∑ a, y a ^ 2 ≤ 1 → ∑ i, (∑ a, y a * x a i) ^ 2 ≤ (1 + κ) * N) →
      (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
        ∑ a, b / 2 * patternField[N, σ, x a] ^ 2 +
        ∑ a, min (b / 2 * patternField[N, σ, g a] ^ 2) K)) ∂patternLaw[M N, N] ≤
          P + b * κ / 2 + ε := by
  have hr : 0 < 1 + κ := by positivity
  obtain ⟨T, hT1, hT⟩ := exists_finset_sum_sq_le_sq_sum_mul_add (ι := ι) (R := 1 + κ)
    (δ := ε / (2 * (b + 1))) (by positivity)
  have hδ : b / 2 * (ε / (2 * (b + 1))) ≤ ε / 4 := by
    have : b / 2 * (ε / (2 * (b + 1))) = ε / 4 * (b / (b + 1)) := by field_simp; ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have hf : Measurable fun y : ℝ => min (b / 2 * y ^ 2) K := by fun_prop
  have hC (y : ℝ) : |min (b / 2 * y ^ 2) K| ≤ Real.nnabs K := abs_min_half_mul_sq_le hb K y
  have hB (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) : teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + (b / 2 * (1 + κ) * s ^ 2 + ε / 4) ≤
        P + b * κ / 2 + ε / 4 := by
    have h1 := teacherParisiValue_min_half_mul_sq_add_le hb hα.le (e := fun s => b / 2 * s ^ 2)
      (by fun_prop) hP K hs
    have h2 : s ^ 2 ≤ 1 := ((sq_lt_one_iff_abs_lt_one s).2 (abs_lt.2 hs)).le
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ b * κ / 2)
    linarith
  have hcover := eventually_forall_integral_log_sum_exp_add_sum_le_of_cover (l := atTop)
    (S := fun N => Fin N → ℤˣ) (ι := fun N => Fin (M N)) (X := fun N _ => Fin N → ℝ)
    (μ := fun N _ => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (g := fun N _ σ y => min (b / 2 * patternField[N, σ, y] ^ 2) K) (fun _ _ σ => by fun_prop)
    (fun _ _ _ _ => hC _) tendsto_natCast_atTop_atTop (by simpa only [Fintype.card_fin] using hM) T
    (by positivity : 0 < ε / 4)
  filter_upwards [hcover, eventually_ne_atTop 0,
    eventually_forall_integral_log_sum_exp_add_vector_overlap_le_of_bounded hf hC hα hM
      (g := fun s => b / 2 * (1 + κ) * s ^ 2 + ε / 4) (by fun_prop)
      hB (by positivity : 0 < ε / 4)] with N hcov hN0 hvec x hx
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  simp only [log_inv_two_pow_mul_sum_exp, ← add_assoc] at hvec ⊢
  refine (hcov _ (fun y σ => -Real.log (2 ^ N) + N * (b / 2 * (1 + κ) * ((N : ℝ)⁻¹ * ∑ i,
    (∑ a, y.val a * x a i) / √(1 + κ) * ((σ i : ℤ) : ℝ)) ^ 2 + ε / 4)) (P + b * κ / 2 + ε / 4 +
      ε / 4) (fun σ => ?_) fun y => hvec _ ?_).trans (by linarith)
  · obtain ⟨y, hy, h⟩ := hT _ (sum_sq_overlap_le hN0 hr hx σ)
    refine ⟨⟨y, hy⟩, ?_⟩
    have e (a : ι) : patternField[N, σ, x a] ^ 2 =
        N * ((N : ℝ)⁻¹ * ∑ i, x a i * ((σ i : ℤ) : ℝ)) ^ 2 := by
      rw [patternField_sq_eq]
      field_simp
    rw [inv_mul_sum_sum_mul_div_mul, div_pow, Real.sq_sqrt hr.le, ← Finset.mul_sum]
    simp only [e, ← Finset.mul_sum]
    have h2 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ N * (b / 2))
    have h3 := mul_le_mul_of_nonneg_left hδ hN1.le
    have h4 (t : ℝ) : b / 2 * (1 + κ) * (t / (1 + κ)) = b / 2 * t := by field_simp
    rw [h4]
    linarith
  · simp only [div_pow, ← Finset.sum_div, Real.sq_sqrt hr.le]
    exact (div_le_iff₀' hr).2 (hx _ (hT1 _ y.property))

/-- **The Hopfield model with Gaussian patterns and finitely many given patterns.** Let `b ≥ 0`, and
let `P` be the limit as `K → ∞` of the suprema over `s ∈ (-1, 1)` of the variational value at the
overlap `s` for the activation `min (b y² / 2) K`, plus `b s² / 2`. Let `M N / N → α > 0`, let
`κ ≥ 0` and `ε > 0`, and let `ι` be a finite set. For all large `N` and all vectors `x a`, `a ∈ ι`,
such that every combination of them with coefficients of norm at most `1` has the squared norm at
most `(1 + κ) N`, the mean free energy per spin of the model with `M N` Gaussian patterns and the
given patterns `x a` is at most `P + b κ / 2 + ε`. The condition says that the matrix of the
overlaps of the given patterns is at most `1 + κ`; it holds for the zero vectors. -/
theorem eventually_forall_integral_log_sum_exp_add_sum_sq_le (hb : 0 ≤ b) {P : ℝ}
    (hP : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + b / 2 * (s : ℝ) ^ 2)) atTop (𝓝 P)) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {κ : ℝ} (hκ : 0 ≤ κ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ι → Fin N → ℝ,
      (∀ y : ι → ℝ, ∑ a, y a ^ 2 ≤ 1 → ∑ i, (∑ a, y a * x a i) ^ 2 ≤ (1 + κ) * N) →
      (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
        ∑ a, b / 2 * patternField[N, σ, x a] ^ 2 +
        ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[M N, N] ≤
          P + b * κ / 2 + ε := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_eventually_integral_abs_min_half_mul_sq_sub_le hα hM b
  have hK : 0 < 2 * (C + 1) / ε := by positivity
  have hCK : C / (2 * (C + 1) / ε) ≤ ε / 2 := by
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [hC _ hK, eventually_forall_integral_log_sum_exp_add_sum_sq_le_of_min (ι := ι) hb
    hP hα hM (2 * (C + 1) / ε) hκ (half_pos hε)] with N h1 h2 x hx
  obtain ⟨hi, h3⟩ := h1 fun σ => ∑ a, b / 2 * patternField[N, σ, x a] ^ 2
  have h4 := (le_abs_self _).trans ((abs_integral_le_integral_abs).trans h3)
  have him : Integrable (fun g : Fin (M N) → Fin N → ℝ => Real.log ((2 ^ N)⁻¹ *
      ∑ σ : Fin N → ℤˣ, Real.exp (∑ a, b / 2 * patternField[N, σ, x a] ^ 2 +
        ∑ a, min (b / 2 * patternField[N, σ, g a] ^ 2) (2 * (C + 1) / ε)))) patternLaw[M N, N] := by
    simp only [log_inv_two_pow_mul_sum_exp]
    exact integrable_log_sum_exp fun σ => (integrable_const _).add ((integrable_const _).add
      (integrable_finsetSum _ fun a _ => .of_bound (Measurable.aestronglyMeasurable (by fun_prop))
        |2 * (C + 1) / ε| (ae_of_all _ fun _ => abs_min_half_mul_sq_le hb _ _)))
  have hiq := hi.add (him.const_mul (N : ℝ)⁻¹)
  simp only [Pi.add_def, sub_add_cancel] at hiq
  rw [integral_sub hiq (him.const_mul _), integral_const_mul, integral_const_mul] at h4
  linarith [h2 x hx]

/-- The energy of `k` patterns with entries in `[-R, R]` is at most `b k R² N / 2`. -/
private theorem sum_half_mul_patternField_sq_le (hb : 0 ≤ b) {N k : ℕ} {R : ℝ}
    {x : Fin k → Fin N → ℝ} (hx : ∀ a i, |x a i| ≤ R) (σ : Fin N → ℤˣ) :
    ∑ a, b / 2 * patternField[N, σ, x a] ^ 2 ≤ N * (b / 2 * k * R ^ 2) := by
  refine (Finset.sum_le_card_nsmul _ _ (N * (b / 2 * R ^ 2)) fun a _ => ?_).trans_eq
    (by simp; ring)
  have h2 : ∑ i, x a i ^ 2 ≤ N * R ^ 2 :=
    (Finset.sum_le_card_nsmul _ _ (R ^ 2) fun i _ => sq_le_sq.2
      ((hx a i).trans (le_abs_self R))).trans_eq (by simp)
  have h3 := (Int.sq_sum_mul_units_cast_le (x a) σ).trans
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  rw [Fintype.card_fin] at h3
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [patternField_sq_eq]
  have h4 := (inv_mul_le_iff₀ hN1).2 h3
  linarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ b / 2)]

/-- The mean free energy per spin of the model with given patterns is nonnegative. -/
private theorem integral_log_sum_exp_add_sum_sq_nonneg (hb : 0 ≤ b) {N m k : ℕ}
    (x : Fin k → Fin N → ℝ) :
    0 ≤ (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
      ∑ a, b / 2 * patternField[N, σ, x a] ^ 2 +
      ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N] := by
  refine mul_nonneg (by positivity) (integral_nonneg fun g => Real.log_nonneg ?_)
  rw [← inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ N ≠ 0)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact le_of_eq_of_le (by simp) (Finset.card_nsmul_le_sum _ _ (1 : ℝ) fun σ _ =>
    Real.one_le_exp (by positivity))

/-- The energy of one configuration, with Gaussian patterns and a base energy `h`, is integrable. -/
private theorem integrable_energy_add_sum_sq {N m : ℕ} (hN : N ≠ 0) (h : (Fin N → ℤˣ) → ℝ)
    (σ : Fin N → ℤˣ) : Integrable (fun g : Fin m → Fin N → ℝ =>
      -Real.log (2 ^ N) + (h σ + ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) patternLaw[m, N] := by
  refine (integrable_const _).add ((integrable_const _).add (integrable_finsetSum _ fun a _ => ?_))
  exact (measurePreserving_eval (fun _ : Fin m => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    a).integrable_comp_of_integrable (g := fun y => b / 2 * patternField[N, σ, y] ^ 2)
      (integrable_comp_patternField hN
        ((TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul (b / 2)) σ)

/-- `k` given patterns with entries in `[-R, R]` increase the mean free energy per spin by at most
`b k R² / 2`. -/
private theorem integral_log_sum_exp_add_sum_sq_le_add_const (hb : 0 ≤ b) {N m k : ℕ} (hN : N ≠ 0)
    {R : ℝ} {x : Fin k → Fin N → ℝ} (hx : ∀ a i, |x a i| ≤ R) :
    (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
        ∑ a, b / 2 * patternField[N, σ, x a] ^ 2 +
        ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N] ≤
      (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
        ∑ a, b / 2 * patternField[N, σ, (0 : Fin k → Fin N → ℝ) a] ^ 2 +
        ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N] + b / 2 * k * R ^ 2 := by
  have h1 := integral_log_sum_exp_le_add_of_injective
    (E := fun (g : Fin m → Fin N → ℝ) (σ : Fin N → ℤˣ) => -Real.log (2 ^ N) +
      (∑ a, b / 2 * patternField[N, σ, x a] ^ 2 + ∑ a, b / 2 * patternField[N, σ, g a] ^ 2))
    (H := fun (g : Fin m → Fin N → ℝ) (σ : Fin N → ℤˣ) => -Real.log (2 ^ N) +
      (∑ a, b / 2 * patternField[N, σ, (0 : Fin k → Fin N → ℝ) a] ^ 2 +
        ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) (integrable_energy_add_sum_sq hN _)
    (integrable_energy_add_sum_sq hN _) Function.injective_id
    (k := N * (b / 2 * k * R ^ 2)) fun g σ => by
      have h2 := sum_half_mul_patternField_sq_le hb hx σ
      have h3 : 0 ≤ ∑ a, b / 2 * patternField[N, σ, (0 : Fin k → Fin N → ℝ) a] ^ 2 := by positivity
      rw [id_eq]
      linarith
  beta_reduce at h1
  simp only [← log_inv_two_pow_mul_sum_exp] at h1
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hN1.le)
  rwa [mul_add, inv_mul_cancel_left₀ hN1.ne'] at h2

/-- A bound for all given patterns with entries in `[-R, R]`, from a bound `B` for the nearly
orthogonal ones: the error is proportional to the squared deviation of the Gram matrix. -/
private theorem integral_log_sum_exp_add_sum_sq_le_add_gram (hb : 0 ≤ b) {N m k : ℕ} (hN : N ≠ 0)
    {κ B R : ℝ} (hκ : 0 < κ) (hB : ∀ x : Fin k → Fin N → ℝ,
      (∀ y : Fin k → ℝ, ∑ a, y a ^ 2 ≤ 1 → ∑ i, (∑ a, y a * x a i) ^ 2 ≤ (1 + κ) * N) →
      (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
        ∑ a, b / 2 * patternField[N, σ, x a] ^ 2 +
        ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N] ≤ B)
    {x : Fin k → Fin N → ℝ} (hx : ∀ a i, |x a i| ≤ R) :
    (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
        ∑ a, b / 2 * patternField[N, σ, x a] ^ 2 +
        ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N] ≤
      B + b / 2 * k * R ^ 2 / (κ * N) ^ 2 *
        ∑ c, ∑ d, (∑ i, (x c i * x d i - if c = d then 1 else 0)) ^ 2 := by
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hC0 : 0 ≤ b / 2 * k * R ^ 2 := by positivity
  set V := ∑ c, ∑ d, (∑ i, (x c i * x d i - if c = d then 1 else 0)) ^ 2 with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases le_total V ((κ * N) ^ 2) with h | h
  · refine (hB x fun y hy => (sum_sq_sum_mul_le x hy).trans ?_).trans
      (le_add_of_nonneg_right (by positivity))
    rw [Fintype.card_fin]
    linarith [(Real.sqrt_le_left (by positivity)).2 h]
  · have h0 := hB 0 fun y _ => by
      simpa using (by positivity : 0 ≤ (1 + κ) * N)
    have h2 := integral_log_sum_exp_add_sum_sq_le_add_const (m := m) hb hN hx
    have h3 : b / 2 * k * R ^ 2 ≤ b / 2 * k * R ^ 2 / (κ * N) ^ 2 * V :=
      (div_mul_cancel₀ _ (by positivity)).symm.trans_le
        (mul_le_mul_of_nonneg_left h (by positivity))
    linarith

/-- The mean over random patterns: a bound `B` for the nearly orthogonal given patterns gives a
bound for the patterns of a set `S` with independent entries in `[-R, R]`, with an error of order
`1 / N`. -/
private theorem integral_integral_log_sum_exp_add_sum_sq_le_add (hb : 0 ≤ b) {N m : ℕ} (hN : N ≠ 0)
    {κ B R : ℝ} (hκ : 0 < κ) {ρ : Fin m → Fin N → Measure ℝ} [∀ a i, IsProbabilityMeasure (ρ a i)]
    (h1 : ∀ a i, ∫ y, y ∂ρ a i = 0) (h2 : ∀ a i, ∫ y, y ^ 2 ∂ρ a i = 1)
    (hR : ∀ a i, ∀ᵐ y ∂ρ a i, |y| ≤ R) (S : Finset (Fin m))
    (hB : ∀ x : Fin S.card → Fin N → ℝ,
      (∀ y : Fin S.card → ℝ, ∑ a, y a ^ 2 ≤ 1 → ∑ i, (∑ a, y a * x a i) ^ 2 ≤ (1 + κ) * N) →
      (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
        ∑ a, b / 2 * patternField[N, σ, x a] ^ 2 +
        ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N] ≤ B) :
    ∫ x : Fin m → Fin N → ℝ, (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ a ∈ S, b / 2 * patternField[N, σ, x a] ^ 2 +
          ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N]
        ∂(Measure.pi fun a => Measure.pi (ρ a)) ≤
      B + b / 2 * S.card * R ^ 2 / (κ * N) ^ 2 * (S.card ^ 2 * (N * R ^ 2)) := by
  let e : Fin S.card ↪ Fin m := S.equivFin.symm.toEmbedding.trans (.subtype _)
  have hsum (F : Fin m → ℝ) : ∑ a ∈ S, F a = ∑ c, F (e c) := by
    rw [← Finset.sum_coe_sort]
    exact (S.equivFin.symm.sum_comp fun a => F a).symm
  -- the deviation of the Gram matrix
  let V (z : Fin S.card → Fin N → ℝ) : ℝ :=
    ∑ c, ∑ d, (∑ i, (z c i * z d i - if c = d then 1 else 0)) ^ 2
  have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun a => Measure.pi (ρ a)) e
  obtain ⟨hVi, hV⟩ := integral_sum_sq_gram_sub_le_of_abs_le (μ := fun c => ρ (e c))
    (fun c => h1 (e c)) (fun c => h2 (e c)) fun c => hR (e c)
  rw [Fintype.card_fin, Fintype.card_fin] at hV
  have hVe : Integrable (fun x : Fin m → Fin N → ℝ => V fun c => x (e c))
      (Measure.pi fun a => Measure.pi (ρ a)) := hmp.integrable_comp_of_integrable hVi
  have hbound := integral_mono_of_nonneg (.of_forall fun x : Fin m → Fin N → ℝ =>
    integral_log_sum_exp_add_sum_sq_nonneg (m := m) hb fun c => x (e c))
    ((integrable_const B).fun_add (hVe.const_mul (b / 2 * S.card * R ^ 2 / (κ * N) ^ 2))) (by
      filter_upwards [Measure.ae_pi_of_ae (p := fun a (y : Fin N → ℝ) => ∀ i, |y i| ≤ R) fun a =>
        Measure.ae_pi_of_ae (p := fun i y => |y| ≤ R) (hR a)] with x hx
      exact integral_log_sum_exp_add_sum_sq_le_add_gram hb hN hκ hB fun c => hx (e c))
  simp only [hsum]
  refine hbound.trans ?_
  rw [integral_add (integrable_const _) (hVe.const_mul _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul,
    hmp.integral_comp_of_aestronglyMeasurable (g := V) hVi.aestronglyMeasurable]
  gcongr

/-- **The Hopfield model with Gaussian patterns and at most** `K` **random patterns.** Let `b`, `P`,
`M` and `α` be as in `eventually_forall_integral_log_sum_exp_add_sum_sq_le`. For `ε > 0` and all
large `N`, let `S` be a set of at most `K` patterns, and let the entries of the patterns be
independent with mean `0` and variance `1` and values in `[-R, R]`. Then the mean free energy per
spin of the model with `M N` Gaussian patterns and the patterns `x a`, `a ∈ S`, is at most `P + ε`.
The number `N` is large in terms of `b`, `K`, `R`, `ε` and the sequence `M` only. -/
theorem eventually_forall_integral_integral_log_sum_exp_add_sum_sq_le (hb : 0 ≤ b) {P : ℝ}
    (hP : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + b / 2 * (s : ℝ) ^ 2)) atTop (𝓝 P)) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (K : ℕ) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (ρ : Fin (M N) → Fin N → Measure ℝ) [∀ a i, IsProbabilityMeasure (ρ a i)],
      (∀ a i, ∫ y, y ∂ρ a i = 0) → (∀ a i, ∫ y, y ^ 2 ∂ρ a i = 1) →
      (∀ a i, ∀ᵐ y ∂ρ a i, |y| ≤ R) → ∀ S : Finset (Fin (M N)), S.card ≤ K →
      ∫ x : Fin (M N) → Fin N → ℝ, (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ a ∈ S, b / 2 * patternField[N, σ, x a] ^ 2 +
          ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[M N, N]
        ∂(Measure.pi fun a => Measure.pi (ρ a)) ≤ P + ε := by
  set κ := ε / (b + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  have hbκ : b * κ / 2 ≤ ε / 2 := by
    have : b * κ = ε * (b / (b + 1)) := by rw [hκ]; ring
    rw [this]
    linarith [mul_le_of_le_one_right hε.le ((div_le_one (by positivity : 0 < b + 1)).2
      (by linarith : b ≤ b + 1))]
  set C := b / 2 * K * R ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hlim : Tendsto (fun N : ℕ => C / κ ^ 2 * (K ^ 2 * R ^ 2) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C / κ ^ 2 * (K ^ 2 * R ^ 2))
  filter_upwards [(Finset.range (K + 1)).eventually_all.2 fun k _ =>
      eventually_forall_integral_log_sum_exp_add_sum_sq_le (ι := Fin k) hb hP hα hM hκ0.le
        (by positivity : 0 < ε / 4), hlim.eventually_lt_const (by positivity : 0 < ε / 4),
      eventually_ne_atTop 0] with N hN hNε hN0 ρ _ h1 h2 hR S hS
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  have h := integral_integral_log_sum_exp_add_sum_sq_le_add hb hN0 hκ0 h1 h2 hR S
    (hN S.card (Finset.mem_range.2 (Nat.lt_succ_of_le hS)))
  have h5 : b / 2 * S.card * R ^ 2 / (κ * N) ^ 2 * (S.card ^ 2 * (N * R ^ 2)) ≤
      C / κ ^ 2 * (K ^ 2 * R ^ 2) * (N : ℝ)⁻¹ := by
    have hSK' : (S.card : ℝ) ≤ K := Nat.cast_le.2 hS
    calc _ ≤ C / (κ * N) ^ 2 * (K ^ 2 * (N * R ^ 2)) := by rw [hC]; gcongr
      _ = _ := by field_simp
  linarith

end SpinGlasses
