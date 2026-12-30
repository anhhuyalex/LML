/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MemLpDotProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AverageLipschitz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.BoundedMoments
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SupMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentEnergyConcentration
import LeanMachineLearning.ForMathlib.Probability.Moments.LipschitzVariance
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldCondensedPattern
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticTruncation
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Retained patterns as external fields

By `HopfieldRetainedLowerBound.lean`, the free energy of the Hopfield model with independent bounded
entries is given by models with Gaussian patterns and finitely many patterns `x a` that keep their
law. This file replaces the energy of these patterns by an external field. If `m a` is the overlap
of a configuration with `x a`, their energy is `N b |m|² / 2`, and
`b |m|² / 2 = b y ⬝ m - b |y|² / 2 + b |m - y|² / 2` for every vector `y`. The term
`N b y ⬝ m` is the energy of the external field `b ∑ a, y a x a`.

* For every `y` the field gives a lower bound.
* The overlaps lie in a bounded set. So one vector `y` of a finite set `T` is close to `m`, and the
  sum over `T` of the partition functions with the fields is an upper bound. For given patterns
  `x a` this changes the mean free energy per spin by `o(1)`.
* The mean free energy with a field is a Lipschitz function of the field. So its variance as a
  function of the random patterns `x a` is of order `1 / N`, and the maximum over `T` can be taken
  after the mean over the patterns.

## Main results

* `SpinGlasses.integral_log_sum_exp_field_sub_le`: the lower bound.
* `SpinGlasses.exists_finset_eventually_forall_integral_log_sum_exp_sq_le_of_field`: the upper bound
  for given patterns.
* `SpinGlasses.memLp_and_integral_abs_integral_log_sum_exp_field_sub_le`: the fluctuations.
* `SpinGlasses.exists_finset_eventually_abs_integral_integral_log_sum_exp_sq_sub_sup'_field_le`: the
  comparison for random patterns.

## References

* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306, Theorem 1.4: the case of random signs. No source was found for
  other laws of the entries.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

open scoped IsingPerturbation

variable {b α : ℝ} {M : ℕ → ℕ} {ι : Type*} [Fintype ι]

/-- A finite set `T` of vectors such that every vector `m` with `∑ a, m a ^ 2 ≤ R` has a squared
distance of at most `δ` to one of them. -/
private theorem exists_finset_sum_sq_sub_le (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : Finset (EuclideanSpace ℝ ι), T.Nonempty ∧
      ∀ m : ι → ℝ, ∑ a, m a ^ 2 ≤ R → ∃ y ∈ T, ∑ a, (m a - y a) ^ 2 ≤ δ := by
  classical
  obtain ⟨T, -, hT, hc⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ ι)
    √R).finite_cover_balls (Real.sqrt_pos.2 hδ)
  refine ⟨insert 0 hT.toFinset, Finset.insert_nonempty _ _, fun m hm => ?_⟩
  obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 (hc (mem_closedBall_zero_iff.2
    (Real.le_sqrt_of_sq_le (by simpa only [EuclideanSpace.real_norm_sq_eq] using hm)) :
      WithLp.toLp 2 m ∈ _))
  refine ⟨y, Finset.mem_insert_of_mem (hT.mem_toFinset.2 hy), ?_⟩
  have h1 := (Real.le_sqrt (norm_nonneg _) hδ.le).1 (mem_ball_iff_norm.1 h).le
  simpa only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply] using h1

/-- Completing the square: the energy of the squares of the fields of the patterns `x a`, in terms
of the external field `b ∑ a, y a x a` and the distance of the overlaps to `y`. -/
theorem sum_half_mul_patternField_sq_eq {N : ℕ} (hN : N ≠ 0) (b : ℝ) (x : ι → Fin N → ℝ)
    (y : ι → ℝ) (σ : Fin N → ℤˣ) :
    ∑ a, b / 2 * patternField[N, σ, x a] ^ 2 =
      ∑ i, b * (∑ a, y a * x a i) * ((σ i : ℤ) : ℝ) - N * (b / 2 * ∑ a, y a ^ 2) +
        N * (b / 2 * ∑ a, ((N : ℝ)⁻¹ * ∑ i, x a i * ((σ i : ℤ) : ℝ) - y a) ^ 2) := by
  have hN1 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h1 : ∑ i, b * (∑ a, y a * x a i) * ((σ i : ℤ) : ℝ) =
      ∑ a, b * y a * ∑ i, x a i * ((σ i : ℤ) : ℝ) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have h3 (t u : ℝ) : N * ((N : ℝ)⁻¹ * t - u) ^ 2 = (N : ℝ)⁻¹ * t ^ 2 - 2 * (u * t) +
      N * u ^ 2 := by
    field_simp
    ring
  have h4 : (N : ℝ) * ∑ a, ((N : ℝ)⁻¹ * ∑ i, x a i * ((σ i : ℤ) : ℝ) - y a) ^ 2 =
      (N : ℝ)⁻¹ * ∑ a, (∑ i, x a i * ((σ i : ℤ) : ℝ)) ^ 2 -
        2 * ∑ a, y a * ∑ i, x a i * ((σ i : ℤ) : ℝ) + N * ∑ a, y a ^ 2 := by
    rw [Finset.mul_sum]
    simp only [h3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, mul_left_comm _ (b / 2) (∑ a, (_ - _) ^ 2), h4]
  simp only [patternField_sq_eq, mul_assoc, ← Finset.mul_sum]
  ring

/-- **External fields give a lower bound.** For `b ≥ 0`, all patterns `x a` and all numbers `y a`,
the mean free energy per spin with the external field `b ∑ a, y a x a`, minus `b |y|² / 2`, is at
most the one with the squares of the fields of the patterns `x a`. This holds for every `N ≠ 0`. -/
theorem integral_log_sum_exp_field_sub_le (hb : 0 ≤ b) {N m : ℕ} (hN : N ≠ 0) (x : ι → Fin N → ℝ)
    (y : ι → ℝ) :
    (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
        ∑ i, b * (∑ a, y a * x a i) * ((σ i : ℤ) : ℝ) +
        ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N] - b / 2 * ∑ a, y a ^ 2 ≤
      (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
        ∑ a, b / 2 * patternField[N, σ, x a] ^ 2 +
        ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N] := by
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have h := integral_log_sum_exp_le_add_of_injective (k := N * (b / 2 * ∑ a, y a ^ 2))
    (E := fun (g : Fin m → Fin N → ℝ) (σ : Fin N → ℤˣ) => -Real.log (2 ^ N) +
      (∑ i, b * (∑ a, y a * x a i) * ((σ i : ℤ) : ℝ) + ∑ a, b / 2 * patternField[N, σ, g a] ^ 2))
    (H := fun (g : Fin m → Fin N → ℝ) (σ : Fin N → ℤˣ) => -Real.log (2 ^ N) +
      (∑ a, b / 2 * patternField[N, σ, x a] ^ 2 + ∑ a, b / 2 * patternField[N, σ, g a] ^ 2))
    (integrable_energy_add_sum_sq hN _) (integrable_energy_add_sum_sq hN _)
    Function.injective_id fun g σ => by
      have h1 := sum_half_mul_patternField_sq_eq hN b x y σ
      have h2 : 0 ≤ N * (b / 2 * ∑ a, ((N : ℝ)⁻¹ * ∑ i, x a i * ((σ i : ℤ) : ℝ) - y a) ^ 2) := by
        positivity
      rw [id_eq]
      linarith
  beta_reduce at h
  simp only [← log_inv_two_pow_mul_sum_exp] at h
  have h1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hN1.le)
  rwa [mul_add, inv_mul_cancel_left₀ hN1.ne', ← sub_le_iff_le_add] at h1

/-- The mean free energy with an additional energy `h + d` and the truncated squares of the fields
is at most the one with the additional energy `h` and the squares, plus `d`. -/
private theorem integral_log_sum_exp_add_min_le (hb : 0 ≤ b) {N M : ℕ} (hN : N ≠ 0)
    (h : (Fin N → ℤˣ) → ℝ) (K d : ℝ) :
    ∫ g, Real.log (∑ σ : Fin N → ℤˣ, Real.exp (h σ + d +
        ∑ a, min (b / 2 * patternField[N, σ, g a] ^ 2) K)) ∂patternLaw[M, N] ≤
      ∫ g, Real.log (∑ σ : Fin N → ℤˣ, Real.exp (h σ +
        ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[M, N] + d := by
  refine integral_log_sum_exp_le_add_of_injective (ν := patternLaw[M, N])
    (E := fun g (σ : Fin N → ℤˣ) => h σ + d + ∑ a, min (b / 2 * patternField[N, σ, g a] ^ 2) K)
    (H := fun g (σ : Fin N → ℤˣ) => h σ + ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)
    (fun σ => ?_) (fun σ => ?_) Function.injective_id fun g σ => ?_
  · refine (integrable_const _).add (integrable_finsetSum _ fun a _ => ?_)
    exact .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) |K|
      (ae_of_all _ fun g => abs_min_half_mul_sq_le hb K _)
  · simpa only [zero_add] using integrable_energy_add_sum_sq (b := b) (m := M) hN (c := 0) h σ
  · have h4 : ∑ a, min (b / 2 * patternField[N, σ, g a] ^ 2) K ≤
      ∑ a, b / 2 * patternField[N, σ, g a] ^ 2 := Finset.sum_le_sum fun _ _ => min_le_left _ _
    rw [id_eq]
    linarith

/-- **Finitely many external fields give an upper bound,** for given patterns. Let `b ≥ 0` and
`M N / N → α > 0`. For all `R` and `ε > 0` there is a finite set `T` of vectors such that for all
large `N` and all patterns `x a`, whose overlaps with every configuration have a sum of squares of
at most `R`, the following holds. If the mean free energy per spin with the external field
`b ∑ a, y a x a`, minus `b |y|² / 2`, is at most `P` for every `y ∈ T`, then the one with the
squares of the fields of the patterns `x a` is at most `P + ε`. -/
theorem exists_finset_eventually_forall_integral_log_sum_exp_sq_le_of_field (hb : 0 ≤ b)
    (hα : 0 < α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ T : Finset (EuclideanSpace ℝ ι), T.Nonempty ∧ ∀ᶠ N : ℕ in atTop, ∀ x : ι → Fin N → ℝ,
      (∀ σ : Fin N → ℤˣ, ∑ a, ((N : ℝ)⁻¹ * ∑ i, x a i * ((σ i : ℤ) : ℝ)) ^ 2 ≤ R) → ∀ P : ℝ,
      (∀ y ∈ T, (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
        ∑ i, b * (∑ a, y a * x a i) * ((σ i : ℤ) : ℝ) +
        ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[M N, N] -
          b / 2 * ∑ a, y a ^ 2 ≤ P) →
      (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
        ∑ a, b / 2 * patternField[N, σ, x a] ^ 2 +
        ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[M N, N] ≤ P + ε := by
  obtain ⟨T, hT0, hT⟩ := exists_finset_sum_sq_sub_le (ι := ι) R
    (δ := ε / (2 * (b + 1))) (by positivity)
  have hδ : b / 2 * (ε / (2 * (b + 1))) ≤ ε / 4 := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨C, hC0, hC⟩ :=
    exists_forall_eventually_integral_log_sum_exp_half_mul_sq_le_min_add hα hM b
  obtain ⟨K, hK, hCK⟩ : ∃ K, 0 < K ∧ C / K ≤ ε / 4 := ⟨4 * (C + 1) / ε, by positivity, by
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith⟩
  have hcover := eventually_forall_integral_log_sum_exp_add_sum_le_of_cover (l := atTop)
    (S := fun N => Fin N → ℤˣ) (ι := fun N => Fin (M N)) (X := fun N _ => Fin N → ℝ)
    (μ := fun N _ => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (g := fun N _ σ y => min (b / 2 * patternField[N, σ, y] ^ 2) K) (C := Real.nnabs K)
    (fun _ _ σ => by fun_prop) (fun _ _ _ _ => abs_min_half_mul_sq_le hb K _)
    tendsto_natCast_atTop_atTop (by simpa only [Fintype.card_fin] using hM) T
    (by positivity : 0 < ε / 4)
  refine ⟨T, hT0, ?_⟩
  filter_upwards [hC K hK, hcover, eventually_ne_atTop 0] with N h1 hcov hN x hx P hP
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  refine (h1 _).trans ?_
  simp only [log_inv_two_pow_mul_sum_exp, ← add_assoc] at hP ⊢
  have h2 := hcov (fun σ => -Real.log (2 ^ N) + ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)
    (fun y σ => -Real.log (2 ^ N) + ∑ i, b * (∑ a, y.val a * x a i) * ((σ i : ℤ) : ℝ) +
      N * (ε / 4 - b / 2 * ∑ a, y.val a ^ 2)) (P + ε / 4) (fun σ => ?_) fun y => ?_
  · linarith
  · obtain ⟨y, hy, h⟩ := hT _ (hx σ)
    refine ⟨⟨y, hy⟩, ?_⟩
    have h3 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ b / 2)).trans hδ) hN1.le
    rw [sum_half_mul_patternField_sq_eq hN b x y σ]
    linarith
  · have h := mul_le_mul_of_nonneg_left (integral_log_sum_exp_add_min_le (M := M N) hb hN
      (fun σ => -Real.log (2 ^ N) + ∑ i, b * (∑ a, y.val a * x a i) * ((σ i : ℤ) : ℝ)) K
      (N * (ε / 4 - b / 2 * ∑ a, y.val a ^ 2))) (inv_nonneg.2 hN1.le)
    rw [mul_add, inv_mul_cancel_left₀ hN1.ne'] at h
    linarith [hP y.val y.property]

/-- The mean free energy is a Lipschitz function of the external field, with constant `1` for the
sum of the absolute values. -/
theorem abs_integral_log_sum_exp_field_sub_le {N m : ℕ} (hN : N ≠ 0) (v w : Fin N → ℝ) :
    |∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (∑ i, v i * ((σ i : ℤ) : ℝ) +
        ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N] -
      ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (∑ i, w i * ((σ i : ℤ) : ℝ) +
        ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N]| ≤ ∑ i, |v i - w i| := by
  have hi (v : Fin N → ℝ) := integrable_log_sum_exp fun σ => integrable_energy_add_sum_sq (b := b)
    (m := m) hN (c := -Real.log (2 ^ N)) (fun σ => ∑ i, v i * ((σ i : ℤ) : ℝ)) σ
  simp only [log_inv_two_pow_mul_sum_exp]
  rw [← integral_sub (hi v) (hi w)]
  refine (norm_integral_le_of_ae_norm_le (E := ℝ) (ae_of_all _ fun g => ?_)).trans_eq rfl
  have h := abs_log_sum_exp_sub_le_of_forall (M := ∑ i, |v i - w i|)
    (fun σ : Fin N → ℤˣ => -Real.log (2 ^ N) + ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)
    (fun σ => ∑ i, v i * ((σ i : ℤ) : ℝ)) (fun σ => ∑ i, w i * ((σ i : ℤ) : ℝ)) fun σ => by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [← sub_mul, abs_mul]
      rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
  simpa only [Real.norm_eq_abs, add_left_comm (∑ i, _)] using h

/-- The mean over the Gaussian patterns of the free energy in the external field `v` is a measurable
function of `v`. -/
private theorem measurable_integral_log_sum_exp_field {N m : ℕ} :
    Measurable fun v : Fin N → ℝ => ∫ g, Real.log ((2 ^ N)⁻¹ *
      ∑ σ : Fin N → ℤˣ, Real.exp (∑ i, v i * ((σ i : ℤ) : ℝ) +
        ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N] :=
  (Measurable.stronglyMeasurable
    (f := fun p : (Fin N → ℝ) × (Fin m → Fin N → ℝ) => Real.log ((2 ^ N)⁻¹ *
      ∑ σ : Fin N → ℤˣ, Real.exp (∑ i, p.1 i * ((σ i : ℤ) : ℝ) +
        ∑ a, b / 2 * patternField[N, σ, p.2 a] ^ 2)))
    (by fun_prop)).integral_prod_right'.measurable

/-- The mean over the Gaussian patterns of the free energy in the random external field
`∑ a, c a x a` is square integrable, if the entries of the `x a` are independent and square
integrable. -/
theorem memLp_integral_log_sum_exp_field {N m : ℕ} (hN : N ≠ 0)
    {ρ : ι → Fin N → Measure ℝ} [∀ a i, IsProbabilityMeasure (ρ a i)]
    (h2 : ∀ a i, MemLp (fun t : ℝ => t) 2 (ρ a i)) (c : ι → ℝ) :
    MemLp (fun x : ι → Fin N → ℝ => ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
      Real.exp (∑ i, (∑ a, c a * x a i) * ((σ i : ℤ) : ℝ) +
        ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N]) 2
      (Measure.pi fun a => Measure.pi (ρ a)) :=
  (memLp_and_variance_comp_sum_mul_le measurable_integral_log_sum_exp_field
    (abs_integral_log_sum_exp_field_sub_le hN) h2 c).1

/-- **The fluctuations of the mean free energy in a random field.** Let the entries of the patterns
`x a` be independent with values in `[-R, R]`, and let the external field be `∑ a, c a x a`. The
mean over the Gaussian patterns of the free energy per spin, minus a constant `d`, is square
integrable as a function of `x`, and its mean absolute deviation is at most
`(∑ a, c a² R² / N) ^ (1 / 2)`. -/
theorem memLp_and_integral_abs_integral_log_sum_exp_field_sub_le {N m : ℕ} (hN : N ≠ 0) {R : ℝ}
    {ρ : ι → Fin N → Measure ℝ} [∀ a i, IsProbabilityMeasure (ρ a i)]
    (hR : ∀ a i, ∀ᵐ t ∂ρ a i, |t| ≤ R) (c : ι → ℝ) (d : ℝ)
    {X : (ι → Fin N → ℝ) → ℝ} (hX : ∀ x, X x = (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ *
      ∑ σ : Fin N → ℤˣ, Real.exp (∑ i, (∑ a, c a * x a i) * ((σ i : ℤ) : ℝ) +
        ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N] - d) :
    MemLp X 2 (Measure.pi fun a => Measure.pi (ρ a)) ∧
      ∫ x, |X x - ∫ x', X x' ∂(Measure.pi fun a => Measure.pi (ρ a))|
        ∂(Measure.pi fun a => Measure.pi (ρ a)) ≤ √((∑ a, c a ^ 2 * R ^ 2) * (N : ℝ)⁻¹) := by
  have hN1 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  obtain ⟨h1, h2⟩ := memLp_and_variance_comp_sum_mul_le
    measurable_integral_log_sum_exp_field (abs_integral_log_sum_exp_field_sub_le hN) (ρ := ρ)
    (fun a i => .of_bound (by fun_prop) R (hR a i)) c
  have hV (a : ι) (i : Fin N) : Var[fun t => t; ρ a i] ≤ R ^ 2 := by
    have h := integrable_and_integral_norm_pow_le_of_ae_norm_le (f := fun t : ℝ => t)
      (ν := ρ a i) (by fun_prop) (hR a i) 2
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact (variance_le_expectation_sq (by fun_prop)).trans h.2
  obtain rfl : X = _ := funext hX
  have h3 := (h1.const_mul (N : ℝ)⁻¹).sub (memLp_const d)
  refine ⟨h3, (integrable_and_integral_abs_le_sqrt (h3.aestronglyMeasurable.sub
    aestronglyMeasurable_const) (h3.sub (memLp_const _)).integrable_sq ?_).2⟩
  refine (variance_eq_integral h3.aestronglyMeasurable.aemeasurable).symm.trans_le ?_
  have h4 : ∑ a, c a ^ 2 * ∑ i, Var[fun t => t; ρ a i] ≤ N * ∑ a, c a ^ 2 * R ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hV a i).trans_eq
      (by simp)) (sq_nonneg _)
  refine (variance_sub_const (h1.const_mul (N : ℝ)⁻¹).aestronglyMeasurable d).trans_le ?_
  rw [variance_const_mul]
  refine (mul_le_mul_of_nonneg_left (h2.trans h4) (sq_nonneg _)).trans_eq ?_
  have key (A : ℝ) : (N : ℝ)⁻¹ ^ 2 * (N * A) = A * (N : ℝ)⁻¹ := by field_simp
  exact key _

/-- The overlap of a configuration with a vector with entries in `[-R, R]` is in `[-R, R]`. -/
private theorem sq_inv_mul_sum_mul_units_le {N : ℕ} {R : ℝ} {v : Fin N → ℝ} (hv : ∀ i, |v i| ≤ R)
    (σ : Fin N → ℤˣ) : ((N : ℝ)⁻¹ * ∑ i, v i * ((σ i : ℤ) : ℝ)) ^ 2 ≤ R ^ 2 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa using sq_nonneg R
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h := Int.abs_sum_mul_units_cast_le_card_mul hv σ
  rw [Fintype.card_fin] at h
  refine sq_le_sq.2 (le_trans ?_ (le_abs_self R))
  rwa [abs_mul, abs_of_pos (inv_pos.2 hN1), inv_mul_le_iff₀ hN1]

/-- The mean over the Gaussian patterns of the free energy with the squares of the fields of the
patterns `x a` is an integrable function of `x`, if the entries are square integrable. -/
theorem integrable_integral_log_sum_exp_add_sum_sq {N m : ℕ} (hN : N ≠ 0)
    {ρ : ι → Fin N → Measure ℝ} [∀ a i, IsProbabilityMeasure (ρ a i)]
    (h2 : ∀ a i, MemLp (fun t : ℝ => t) 2 (ρ a i)) :
    Integrable (fun x : ι → Fin N → ℝ => ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
      ∑ a, b / 2 * patternField[N, σ, x a] ^ 2 + ∑ a, b / 2 * patternField[N, σ, g a] ^ 2))
        ∂patternLaw[m, N]) (Measure.pi fun a => Measure.pi (ρ a)) := by
  have h := integrable_log_sum_exp (μ := (Measure.pi fun a => Measure.pi (ρ a)).prod
    patternLaw[m, N]) (H := fun p (σ : Fin N → ℤˣ) => -Real.log (2 ^ N) +
      (∑ a, b / 2 * patternField[N, σ, p.1 a] ^ 2 + ∑ a, b / 2 * patternField[N, σ, p.2 a] ^ 2))
    fun σ => ?_
  · simp only [log_inv_two_pow_mul_sum_exp]
    exact h.integral_prod_left
  · have h5 : Integrable (fun x : ι → Fin N → ℝ => ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)
        (Measure.pi fun a => Measure.pi (ρ a)) :=
      integrable_finsetSum _ fun a _ => (measurePreserving_eval (fun a => Measure.pi (ρ a))
        a).integrable_comp_of_integrable (g := fun y => b / 2 * patternField[N, σ, y] ^ 2)
          ((memLp_dotProduct_pi (h2 a) _).integrable_sq.const_mul _)
    have h6 := integrable_energy_add_sum_sq (b := b) (m := m) hN (c := 0) (fun _ => 0) σ
    simp only [zero_add] at h6
    exact (integrable_const _).add ((h5.comp_fst _).add (h6.comp_snd _))

/-- **Retained patterns are external fields.** Let `b ≥ 0` and `M N / N → α > 0`, and let `ι` be a
finite set. For all `R` and `ε > 0` there is a finite set `T` of vectors such that the following
holds for all large `N` and all independent entries of the patterns `x a`, `a ∈ ι`, with values in
`[-R, R]`. The mean free energy per spin of the model with `M N` Gaussian patterns and the patterns
`x a` differs by at most `ε` from the maximum over `y ∈ T` of the mean free energy per spin with
`M N` Gaussian patterns and the external field `b ∑ a, y a x a`, minus `b |y|² / 2`. The entries
need neither the mean `0` nor the variance `1`. -/
theorem exists_finset_eventually_abs_integral_integral_log_sum_exp_sq_sub_sup'_field_le
    (hb : 0 ≤ b) (hα : 0 < α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {R : ℝ}
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Finset (EuclideanSpace ℝ ι)) (hT : T.Nonempty), ∀ᶠ N : ℕ in atTop,
      ∀ (ρ : ι → Fin N → Measure ℝ) [∀ a i, IsProbabilityMeasure (ρ a i)],
      (∀ a i, ∀ᵐ t ∂ρ a i, |t| ≤ R) →
      |∫ x : ι → Fin N → ℝ, (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
          ∑ a, b / 2 * patternField[N, σ, x a] ^ 2 +
          ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[M N, N]
          ∂(Measure.pi fun a => Measure.pi (ρ a)) -
        T.sup' hT fun y => ∫ x : ι → Fin N → ℝ, (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ *
          ∑ σ : Fin N → ℤˣ, Real.exp (∑ i, b * (∑ a, y a * x a i) * ((σ i : ℤ) : ℝ) +
            ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[M N, N]
          ∂(Measure.pi fun a => Measure.pi (ρ a)) - b / 2 * ∑ a, y a ^ 2| ≤ ε := by
  obtain ⟨T, hT, hup⟩ := exists_finset_eventually_forall_integral_log_sum_exp_sq_le_of_field
    (ι := ι) hb hα hM (Fintype.card ι * R ^ 2) (half_pos hε)
  have hlim : Tendsto (fun N : ℕ => ∑ y ∈ T, √((∑ a, (b * y a) ^ 2 * R ^ 2) * (N : ℝ)⁻¹)) atTop
      (𝓝 0) := by
    refine (tendsto_finsetSum T fun y _ => ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (∑ a, (b * y a) ^ 2 * R ^ 2)).sqrt).trans_eq (by simp)
  refine ⟨T, hT, ?_⟩
  filter_upwards [hup, hlim.eventually_le_const (half_pos hε), eventually_ne_atTop 0]
    with N hN hdev hN0 ρ _ hρ
  set Ψ : (ι → Fin N → ℝ) → ℝ := fun x => (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ *
    ∑ σ : Fin N → ℤˣ, Real.exp (∑ a, b / 2 * patternField[N, σ, x a] ^ 2 +
      ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[M N, N]
  set X : EuclideanSpace ℝ ι → (ι → Fin N → ℝ) → ℝ := fun y x => (N : ℝ)⁻¹ * ∫ g, Real.log
    ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (∑ i, b * (∑ a, y a * x a i) * ((σ i : ℤ) : ℝ) +
      ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[M N, N] - b / 2 * ∑ a, y a ^ 2
  have hΨ : Integrable Ψ (Measure.pi fun a => Measure.pi (ρ a)) :=
    (integrable_integral_log_sum_exp_add_sum_sq hN0 fun a i =>
      .of_bound (by fun_prop) R (hρ a i)).const_mul _
  have hX (y : EuclideanSpace ℝ ι) : MemLp (X y) 2 (Measure.pi fun a => Measure.pi (ρ a)) ∧
      ∫ x, |X y x - ∫ x', X y x' ∂(Measure.pi fun a => Measure.pi (ρ a))|
        ∂(Measure.pi fun a => Measure.pi (ρ a)) ≤ √((∑ a, (b * y a) ^ 2 * R ^ 2) * (N : ℝ)⁻¹) :=
    memLp_and_integral_abs_integral_log_sum_exp_field_sub_le (b := b) (m := M N) hN0 hρ
      (fun a => b * y a) (b / 2 * ∑ a, y a ^ 2) fun x => by
        have h (i : Fin N) : b * ∑ a, y a * x a i = ∑ a, b * y a * x a i := by
          simp only [Finset.mul_sum, mul_assoc]
        simp only [X, h]
  have hXi (y : EuclideanSpace ℝ ι) := (hX y).1.integrable one_le_two
  have hXe (y : EuclideanSpace ℝ ι) : ∫ x, X y x ∂(Measure.pi fun a => Measure.pi (ρ a)) =
      ∫ x : ι → Fin N → ℝ, (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ *
          ∑ σ : Fin N → ℤˣ, Real.exp (∑ i, b * (∑ a, y a * x a i) * ((σ i : ℤ) : ℝ) +
            ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[M N, N]
          ∂(Measure.pi fun a => Measure.pi (ρ a)) - b / 2 * ∑ a, y a ^ 2 := by
    have h := (hXi y).add (integrable_const (b / 2 * ∑ a, y a ^ 2))
    simp only [X, Pi.add_def, sub_add_cancel] at h
    rw [integral_sub h (integrable_const _), integral_const, probReal_univ, one_smul]
  simp only [← hXe]
  obtain ⟨hs, hs'⟩ := integrable_and_integral_sup'_le_sup'_integral_add hT fun y _ => hXi y
  refine abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 ?_, sub_le_iff_le_add'.2 ?_⟩
  · have h1 : ∫ x, Ψ x ∂(Measure.pi fun a => Measure.pi (ρ a)) ≤
        ∫ x, (T.sup' hT (fun y => X y x) + ε / 2) ∂(Measure.pi fun a => Measure.pi (ρ a)) := by
      refine integral_mono_ae hΨ (hs.add (integrable_const _)) ?_
      filter_upwards [Measure.ae_pi_of_ae (p := fun a (v : Fin N → ℝ) => ∀ i, |v i| ≤ R) fun a =>
        Measure.ae_pi_of_ae (p := fun _ (t : ℝ) => |t| ≤ R) (hρ a)] with x hx
      exact hN x (fun σ => (Finset.sum_le_card_nsmul _ _ (R ^ 2) fun a _ =>
        sq_inv_mul_sum_mul_units_le (hx a) σ).trans_eq (by simp)) _ fun y hy =>
        Finset.le_sup' (fun y => X y x) hy
    rw [integral_add hs (integrable_const _), integral_const, probReal_univ, one_smul] at h1
    linarith [Finset.sum_le_sum fun y (_ : y ∈ T) => (hX y).2]
  · exact (Finset.sup'_le _ _ fun y _ => integral_mono (hXi y) hΨ fun x =>
      integral_log_sum_exp_field_sub_le hb hN0 x y).trans (le_add_of_nonneg_right hε.le)

end SpinGlasses
