/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ConfinedLogPartitionDerivative
import LeanMachineLearning.ForMathlib.Probability.Moments.MomentTail

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.DisorderConcentration
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Moments

/-!
# The Shcherbina--Tirozzi model: concentration of the free energy

The free energy `N⁻¹ log Z` of the Shcherbina--Tirozzi model with a smooth potential is close to
its mean with a probability that is exponentially close to one, uniformly in the confinement `κ`
in a compact interval of `(0, ∞)`, in the field `h` in a bounded interval, and in the number of
constraints `M ≤ 10 N`. The derivative of the free energy along a line of the disorder is a Gibbs
average of a linear function of the configuration, so it is controlled by `⟨‖σ‖²⟩`, and the
concentration theorem for functions of the disorder applies.

## Main results

* `SpinGlasses.hasDerivAt_log_integral_exp_neg_shcherbinaTirozziHamiltonian_line` and
  `SpinGlasses.exists_hasDerivAt_shcherbinaTirozzi_freeEnergy_line`: the derivative along a line
  of the disorder and its bound.
* `SpinGlasses.exists_abs_shcherbinaTirozzi_freeEnergy_le`: the growth of the free energy in the
  disorder.
* `SpinGlasses.exists_measureReal_abs_shcherbinaTirozzi_freeEnergy_sub_integral_ge_le`: the
  exponential concentration.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Springer, 2011, Section 3.1;
  Volume II, Section 8.3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Real SpinGlasses.DisorderNotation

namespace SpinGlasses

variable {N M : ℕ}

/-- The derivative of `-H` in a direction `(Δ, Δ₀)` of the disorder grows at most linearly. -/
private theorem abs_disorderDerivative_le {u : Fin M → ℝ → ℝ} {D : ℝ}
    (hD0 : 0 ≤ D) (hD : ∀ k x, |deriv (u k) x| ≤ D)
    (h : ℝ) (g Δ : Fin M → Fin N → ℝ) (Δ₀ : Fin N → ℝ) (σ : ℝ^N) :
    |(∑ k, deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i) *
        ((Real.sqrt N)⁻¹ * ∑ i, Δ k i * σ i)) + h * ∑ i, Δ₀ i * σ i| ≤
      (D * Real.sqrt (M / N) + |h|) * Real.sqrt ((∑ k, ∑ i, Δ k i ^ 2) + ∑ i, Δ₀ i ^ 2) *
        ‖σ‖ := by
  have hA : 0 ≤ ∑ k, ∑ i, Δ k i ^ 2 := by positivity
  have hA₀ : 0 ≤ ∑ i, Δ₀ i ^ 2 := by positivity
  have hlin (a : Fin N → ℝ) : |∑ i, a i * σ i| ≤ Real.sqrt (∑ i, a i ^ 2) * ‖σ‖ := by
    have h1 := abs_real_inner_le_norm (WithLp.toLp 2 a : ℝ^N) σ
    rw [EuclideanSpace.norm_eq (WithLp.toLp 2 a : ℝ^N)] at h1
    simpa [PiLp.inner_apply, mul_comm] using h1
  have hCS : ∑ k, Real.sqrt (∑ i, Δ k i ^ 2) ≤
      Real.sqrt M * Real.sqrt (∑ k, ∑ i, Δ k i ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg M)]
    refine Real.le_sqrt_of_sq_le ((sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun k => Real.sqrt (∑ i, Δ k i ^ 2))).trans_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin]
    congr 1
    exact Finset.sum_congr rfl fun k _ => Real.sq_sqrt (by positivity)
  have h1 : |∑ k, deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i) *
      ((Real.sqrt N)⁻¹ * ∑ i, Δ k i * σ i)| ≤
      D * Real.sqrt (M / N) * Real.sqrt (∑ k, ∑ i, Δ k i ^ 2) * ‖σ‖ := by
    calc _ ≤ ∑ k, D * ((Real.sqrt N)⁻¹ * (Real.sqrt (∑ i, Δ k i ^ 2) * ‖σ‖)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
          exact mul_le_mul (hD k _) (mul_le_mul_of_nonneg_left (hlin _) (by positivity))
            (by positivity) hD0
      _ = D * (Real.sqrt N)⁻¹ * ‖σ‖ * ∑ k, Real.sqrt (∑ i, Δ k i ^ 2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ D * (Real.sqrt N)⁻¹ * ‖σ‖ * (Real.sqrt M * Real.sqrt (∑ k, ∑ i, Δ k i ^ 2)) :=
          mul_le_mul_of_nonneg_left hCS (by positivity)
      _ = _ := by rw [Real.sqrt_div (Nat.cast_nonneg M)]; ring
  have h2 : |h * ∑ i, Δ₀ i * σ i| ≤ |h| * Real.sqrt (∑ i, Δ₀ i ^ 2) * ‖σ‖ := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlin _) (abs_nonneg _)
  have h3 : Real.sqrt (∑ k, ∑ i, Δ k i ^ 2) ≤
      Real.sqrt ((∑ k, ∑ i, Δ k i ^ 2) + ∑ i, Δ₀ i ^ 2) :=
    Real.sqrt_le_sqrt (by linarith only [hA₀])
  have h4 : Real.sqrt (∑ i, Δ₀ i ^ 2) ≤
      Real.sqrt ((∑ k, ∑ i, Δ k i ^ 2) + ∑ i, Δ₀ i ^ 2) :=
    Real.sqrt_le_sqrt (by linarith only [hA])
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← add_mul, add_mul (D * Real.sqrt (M / N))]
  gcongr

/-- Uniform confinement of `-H` along a line of the disorder. -/
private theorem neg_shcherbinaTirozziHamiltonian_line_le (κ h : ℝ) {u : Fin M → ℝ → ℝ}
    (hu0 : ∀ k x, u k x ≤ 0) (g : Fin M → Fin N → ℝ) (g₀ Δ₀ : Fin N → ℝ) {r R : ℝ} (hr : |r| ≤ R)
    (σ : ℝ^N) :
    -shcherbinaTirozziHamiltonian κ h u g (g₀ + r • Δ₀) σ ≤
      0 + |h| * (‖(WithLp.toLp 2 g₀ : ℝ^N)‖ + R * ‖(WithLp.toLp 2 Δ₀ : ℝ^N)‖) * ‖σ‖ -
        κ * ‖σ‖ ^ 2 := by
  have h1 := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) =>
    hu0 k ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i)
  have h3 := abs_real_inner_le_norm (WithLp.toLp 2 (g₀ + r • Δ₀) : ℝ^N) σ
  have h4 : ‖(WithLp.toLp 2 (g₀ + r • Δ₀) : ℝ^N)‖ ≤
      ‖(WithLp.toLp 2 g₀ : ℝ^N)‖ + R * ‖(WithLp.toLp 2 Δ₀ : ℝ^N)‖ := by
    rw [WithLp.toLp_add, WithLp.toLp_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
  have h5 : ∑ i, (g₀ + r • Δ₀) i * σ i = inner ℝ (WithLp.toLp 2 (g₀ + r • Δ₀) : ℝ^N) σ := by
    simp [PiLp.inner_apply, mul_comm]
  have h2 : h * ∑ i, (g₀ + r • Δ₀) i * σ i ≤
      |h| * (‖(WithLp.toLp 2 g₀ : ℝ^N)‖ + R * ‖(WithLp.toLp 2 Δ₀ : ℝ^N)‖) * ‖σ‖ := by
    rw [h5]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h3.trans (by gcongr)) (abs_nonneg _)
  simp only [shcherbinaTirozziHamiltonian]
  linarith only [h1, h2]

/-- The derivative of `-H` along a line of the disorder. -/
private theorem hasDerivAt_neg_shcherbinaTirozziHamiltonian_line (κ h : ℝ) {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, Differentiable ℝ (u k)) (g Δ : Fin M → Fin N → ℝ) (g₀ Δ₀ : Fin N → ℝ) (σ : ℝ^N)
    (r : ℝ) :
    HasDerivAt (fun q : ℝ => -shcherbinaTirozziHamiltonian κ h u (g + q • Δ) (g₀ + q • Δ₀) σ)
      ((∑ k, deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, (g + r • Δ) k i * σ i) *
        ((Real.sqrt N)⁻¹ * ∑ i, Δ k i * σ i)) + h * ∑ i, Δ₀ i * σ i) r := by
  have hlin (a b : Fin N → ℝ) (c : ℝ) : HasDerivAt
      (fun q : ℝ => c * ∑ i, (a i + q * b i) * σ i) (c * ∑ i, b i * σ i) r := by
    have e : (fun q : ℝ => c * ∑ i, (a i + q * b i) * σ i) =
        fun q => c * ∑ i, a i * σ i + q * (c * ∑ i, b i * σ i) := by
      funext q
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    simpa using ((hasDerivAt_id r).mul_const (c * ∑ i, b i * σ i)).const_add
      (c * ∑ i, a i * σ i)
  have hsum : HasDerivAt (fun q => ∑ k, u k ((Real.sqrt N)⁻¹ * ∑ i, (g k i + q * Δ k i) * σ i))
      (∑ k, deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, (g k i + r * Δ k i) * σ i) *
        ((Real.sqrt N)⁻¹ * ∑ i, Δ k i * σ i)) r :=
    HasDerivAt.fun_sum fun k _ => (hu k _).hasDerivAt.comp r (hlin (g k) (Δ k) _)
  refine ((hsum.sub_const (κ * ‖σ‖ ^ 2)).add (hlin g₀ Δ₀ h)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => ?_)
  simp only [shcherbinaTirozziHamiltonian, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Derivative of the logarithm of the partition function along a line of the disorder.** It is
the Gibbs average of the derivative of `-H`. -/
theorem hasDerivAt_log_integral_exp_neg_shcherbinaTirozziHamiltonian_line {κ h : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, Differentiable ℝ (u k)) (hu0 : ∀ k x, u k x ≤ 0) {D : ℝ}
    (hD : ∀ k x, |deriv (u k) x| ≤ D) (g Δ : Fin M → Fin N → ℝ) (g₀ Δ₀ : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u
        (g + r • Δ) (g₀ + r • Δ₀) σ)))
      (∫ σ, (∑ k, deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, (g + t • Δ) k i * σ i) *
          ((Real.sqrt N)⁻¹ * ∑ i, Δ k i * σ i)) + h * ∑ i, Δ₀ i * σ i
        ∂(volume.tilted fun σ : ℝ^N => -shcherbinaTirozziHamiltonian κ h u
          (g + t • Δ) (g₀ + t • Δ₀) σ)) t := by
  have hum := fun k => (hu k).continuous.measurable
  refine hasDerivAt_log_integral_exp_of_confining
    (C := (|D| * Real.sqrt (M / N) + |h|) *
      Real.sqrt ((∑ k, ∑ i, Δ k i ^ 2) + ∑ i, Δ₀ i ^ 2)) (m := 1) hκ
    (e := fun r σ => -shcherbinaTirozziHamiltonian κ h u (g + r • Δ) (g₀ + r • Δ₀) σ)
    (e' := fun r σ => (∑ k, deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, (g + r • Δ) k i * σ i) *
      ((Real.sqrt N)⁻¹ * ∑ i, Δ k i * σ i)) + h * ∑ i, Δ₀ i * σ i)
    (Metric.ball_mem_nhds t one_pos)
    (fun r _ => (measurable_shcherbinaTirozziHamiltonian_apply κ h hum _ _).neg)
    (fun r hr σ => neg_shcherbinaTirozziHamiltonian_line_le κ h hu0 _ g₀ Δ₀ (R := |t| + 1) ?_ σ)
    (fun r _ σ => ?_)
    (fun σ r _ => hasDerivAt_neg_shcherbinaTirozziHamiltonian_line κ h hu g Δ g₀ Δ₀ σ r)
  · rw [Metric.mem_ball, Real.dist_eq] at hr
    linarith only [hr, abs_sub_abs_le_abs_sub r t]
  · refine (abs_disorderDerivative_le (abs_nonneg D)
      (fun k x => (hD k x).trans (le_abs_self D)) h _ Δ Δ₀ σ).trans ?_
    rw [pow_one]
    gcongr
    linarith only

/-- **Gradient of the free energy.** Along every line of the disorder, the derivative `f'` of
`N⁻¹ log Z` satisfies `f'² ≤ K B^* / N² ‖(Δ, Δ₀)‖²`, with
`B^* = N + (∑ g²) ^ (1/2) + ∑ g₀²` and `K` depending only on `κ₀, h₀, D`. -/
theorem exists_hasDerivAt_shcherbinaTirozzi_freeEnergy_line (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ)
      (d Δ : (Fin M → Fin N → ℝ) × (Fin N → ℝ)), κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * N → 1 ≤ N →
      (∀ k x, u k x ≤ 0) → (∀ k x, -D * (1 + |x|) ≤ u k x) → (∀ k, Differentiable ℝ (u k)) →
      (∀ k x, |deriv (u k) x| ≤ D) →
      ∃ f' : ℝ, HasDerivAt (fun t : ℝ => (N : ℝ)⁻¹ * Real.log (∫ σ, Real.exp
          (-shcherbinaTirozziHamiltonian κ h u (d + t • Δ).1 (d + t • Δ).2 σ))) f' 0 ∧
        f' ^ 2 ≤ K * ((N + Real.sqrt (∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) / (N : ℝ) ^ 2) *
          ((∑ k, ∑ i, Δ.1 k i ^ 2) + ∑ i, Δ.2 i ^ 2) := by
  obtain ⟨K₉, hK₉, h319⟩ := exists_integral_sq_norm_pow_shcherbinaTirozziGibbs_le κ₀ h₀ |D| hκ₀
  refine ⟨(4 * |D| + h₀) ^ 2 * K₉, by positivity,
    fun N M κ h u d Δ hκ hh hM hN hu0 hD hud hD1 => ?_⟩
  have hD0 : 0 ≤ |D| := abs_nonneg D
  replace hD (k x) : -|D| * (1 + |x|) ≤ u k x := (mul_le_mul_of_nonneg_right
    (neg_le_neg (le_abs_self D)) (by positivity)).trans (hD k x)
  replace hD1 (k x) : |deriv (u k) x| ≤ |D| := (hD1 k x).trans (le_abs_self D)
  generalize |D| = D at h319 hD0 hD hD1 ⊢
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hum := fun k => (hud k).continuous.measurable
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hder := (hasDerivAt_log_integral_exp_neg_shcherbinaTirozziHamiltonian_line (h := h) hκ0 hud
    hu0 hD1 d.1 Δ.1 d.2 Δ.2 0).const_mul (N : ℝ)⁻¹
  refine ⟨_, hder, ?_⟩
  simp only [zero_smul, add_zero]
  set G := volume.tilted fun σ : ℝ^N => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ with hG
  have : IsProbabilityMeasure G := isProbabilityMeasure_shcherbinaTirozziGibbs hκ0 hum hu0 _ _
  have hid : MemLp (fun σ : ℝ^N => σ) 2 G := memLp_id_shcherbinaTirozziGibbs hκ0 hum hu0 _ _
  set T : ℝ := (∑ k, ∑ i, Δ.1 k i ^ 2) + ∑ i, Δ.2 i ^ 2 with hT
  have hT0 : 0 ≤ T := by positivity
  have hsq : Real.sqrt (M / N) ≤ 4 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ hN0]
    have : (M : ℝ) ≤ 10 * N := by exact_mod_cast hM
    linarith only [this, hN0]
  have hc : D * Real.sqrt (M / N) + |h| ≤ 4 * D + h₀ := by
    linarith only [mul_le_mul_of_nonneg_left hsq hD0, hh]
  have hc0 : 0 ≤ D * Real.sqrt (M / N) + |h| := by positivity
  set X : ℝ^N → ℝ := fun σ => (∑ k, deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i) *
    ((Real.sqrt N)⁻¹ * ∑ i, Δ.1 k i * σ i)) + h * ∑ i, Δ.2 i * σ i with hX
  have hXm : Measurable X := by
    have := fun k => measurable_deriv (u k)
    fun_prop
  have hXb (σ : ℝ^N) : |X σ| ≤ (4 * D + h₀) * Real.sqrt T * ‖σ‖ :=
    (abs_disorderDerivative_le hD0 hD1 h d.1 Δ.1 Δ.2 σ).trans (by gcongr)
  have hXL : MemLp X 2 G := hid.of_le_mul (c := (4 * D + h₀) * Real.sqrt T)
    hXm.aestronglyMeasurable (ae_of_all _ hXb)
  have hmean : (∫ σ, X σ ∂G) ^ 2 ≤ ∫ σ, X σ ^ 2 ∂G := by
    simpa only [Real.norm_eq_abs, sq_abs] using sq_norm_integral_le_integral_sq_norm hXL
  have h2 : ∫ σ, X σ ^ 2 ∂G ≤ ((4 * D + h₀) ^ 2 * T) * ∫ σ, ‖σ‖ ^ (2 * 1) ∂G := by
    have hmom := (h319 N M 1 κ h u d.1 d.2 hκ hh hM (by omega) hum hu0 hD).1
    rw [← integral_const_mul]
    refine integral_mono hXL.integrable_sq (hmom.const_mul _) fun σ => ?_
    have := pow_le_pow_left₀ (abs_nonneg _) (hXb σ) 2
    rw [sq_abs] at this
    exact this.trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt hT0, mul_one])
  have h3 := (h319 N M 1 κ h u d.1 d.2 hκ hh hM (by omega) hum hu0 hD).2
  rw [pow_one, ← hG] at h3
  have h4 := hmean.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
  rw [mul_pow, inv_pow]
  exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring)

/-- **Upper bound for the partition function.** For `u ≤ 0`,
`log Z ≤ (N / 2) log (π / κ) + h² ∑ g₀² / (4 κ)`. -/
theorem log_integral_exp_neg_shcherbinaTirozziHamiltonian_le {κ h : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0) (g : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ) :
    Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u g g₀ σ)) ≤
      N / 2 * Real.log (π / κ) + h ^ 2 * (∑ i, g₀ i ^ 2) / (4 * κ) := by
  set a : ℝ^N := WithLp.toLp 2 fun i => h * g₀ i with ha
  have hna : ‖a‖ ^ 2 = h ^ 2 * ∑ i, g₀ i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_pow h (g₀ i) 2
  have hint := integrable_exp_neg_shcherbinaTirozziHamiltonian (h := h) hκ hu hu0 g g₀
  have h1 : ∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u g g₀ σ) ≤
      (π / κ) ^ ((N : ℝ) / 2) * Real.exp (h ^ 2 * (∑ i, g₀ i ^ 2) / (4 * κ)) := by
    refine (integral_mono hint (integrable_exp_neg_mul_sq_norm_add_inner hκ a)
      fun σ => Real.exp_le_exp.2 ?_).trans_eq ?_
    · have h2 := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) =>
        hu0 k ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i)
      rw [neg_shcherbinaTirozziHamiltonian_eq]
      linarith only [h2]
    · rw [integral_exp_neg_mul_sq_norm_add_inner hκ, finrank_euclideanSpace_fin, hna]
  refine (Real.log_le_log (integral_exp_pos hint) h1).trans_eq ?_
  rw [Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_rpow (by positivity)]

/-- The logarithm of `κ / π` is bounded for `κ` in a compact interval of positive numbers. -/
private theorem abs_log_div_pi_le {κ₀ κ₁ κ : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hκ' : κ ≤ κ₁) :
    |Real.log (κ / π)| ≤ |Real.log (κ₀ / π)| + |Real.log (κ₁ / π)| := by
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have h1 := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hκ Real.pi_pos.le)
  have h2 := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hκ' Real.pi_pos.le)
  rw [abs_le]
  constructor
  · linarith only [h1, neg_abs_le (Real.log (κ₀ / π)), abs_nonneg (Real.log (κ₁ / π))]
  · linarith only [h2, le_abs_self (Real.log (κ₁ / π)), abs_nonneg (Real.log (κ₀ / π))]

/-- **Growth of the free energy.** For `κ₀ ≤ κ ≤ κ₁`, `|h| ≤ h₀` and `M ≤ 10 N`,
`|N⁻¹ log Z| ≤ K B^* / N` with `B^* = N + (∑ g²) ^ (1/2) + ∑ g₀²`. -/
theorem exists_abs_shcherbinaTirozzi_freeEnergy_le (κ₀ κ₁ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ) (g : Fin M → Fin N → ℝ)
      (g₀ : Fin N → ℝ), κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → M ≤ 10 * N → (∀ k, Measurable (u k)) →
      (∀ k x, u k x ≤ 0) → (∀ k x, -D * (1 + |x|) ≤ u k x) →
      |(N : ℝ)⁻¹ * Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u g g₀ σ))| ≤
        K * (N + Real.sqrt (∑ k, ∑ i, g k i ^ 2) + ∑ i, g₀ i ^ 2) / N := by
  set L : ℝ := |Real.log (κ₀ / π)| + |Real.log (κ₁ / π)| with hL
  set C : ℝ := L + |D| * (10 + Real.sqrt (10 / κ₀)) + h₀ ^ 2 / (4 * κ₀) with hC
  have hL0 : 0 ≤ L := by positivity
  refine ⟨C, by positivity, fun N M κ h u g g₀ hκ hκ' hh hM hu hu0 hD => ?_⟩
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hlog : |Real.log (κ / π)| ≤ L := abs_log_div_pi_le hκ₀ hκ hκ'
  set A : ℝ := Real.sqrt (∑ k, ∑ i, g k i ^ 2) with hA
  set A₀ : ℝ := ∑ i, g₀ i ^ 2 with hA₀
  obtain ⟨hA0, hA00⟩ : 0 ≤ A ∧ 0 ≤ A₀ := ⟨Real.sqrt_nonneg _, by positivity⟩
  have hh2 : h ^ 2 ≤ h₀ ^ 2 := sq_le_sq' (abs_le.1 hh).1 (abs_le.1 hh).2
  set Z := ∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u g g₀ σ) with hZ
  have hZ0 : 0 < Z := integral_exp_pos
    (integrable_exp_neg_shcherbinaTirozziHamiltonian (h := h) hκ0 hu hu0 g g₀)
  have hD0 : 0 ≤ |D| := abs_nonneg D
  replace hD (k x) : -|D| * (1 + |x|) ≤ u k x := (mul_le_mul_of_nonneg_right
    (neg_le_neg (le_abs_self D)) (by positivity)).trans (hD k x)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hM' : (M : ℝ) ≤ 10 * N := by exact_mod_cast hM
  have hup : Real.log Z ≤ N * L + h₀ ^ 2 / (4 * κ₀) * A₀ := by
    refine (log_integral_exp_neg_shcherbinaTirozziHamiltonian_le hκ0 hu hu0 g g₀).trans
      (add_le_add ?_ ?_)
    · rw [← inv_div κ π, Real.log_inv]
      nlinarith only [(abs_le.1 hlog).1, hN, hL0]
    · rw [mul_div_right_comm]
      gcongr
  have hlow : -Real.log Z ≤ N * L + |D| * (10 * N + Real.sqrt (10 / κ₀) * A) := by
    have h1 := inv_integral_exp_neg_shcherbinaTirozziHamiltonian_le (h := h) hκ0 hu hu0 hD g g₀
    have h2 := Real.log_le_log (inv_pos.2 hZ0) h1
    rw [Real.log_inv, Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
      (Real.exp_pos _).ne', Real.log_exp, Real.log_rpow (by positivity)] at h2
    refine h2.trans (add_le_add ?_ ?_)
    · nlinarith only [(abs_le.1 hlog).2, hN, hL0]
    · refine mul_le_mul_of_nonneg_left (add_le_add hM' ?_) hD0
      rw [Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hA0
      rw [mul_comm κ, ← div_div]
      exact div_le_div₀ (by norm_num) (div_le_of_le_mul₀ hN (by norm_num) hM') hκ₀ hκ
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hN), ← div_eq_inv_mul]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hN
  all_goals
    have e1 : 0 ≤ L * (A + A₀) := by positivity
    have e2 : 0 ≤ |D| * 10 * (A + A₀) := by positivity
    have e3 : 0 ≤ |D| * Real.sqrt (10 / κ₀) * (N + A₀) := by positivity
    have e4 : 0 ≤ h₀ ^ 2 / (4 * κ₀) * (N + A) := by positivity
    have e5 : 0 ≤ |D| * (10 * N + Real.sqrt (10 / κ₀) * A) := by positivity
    have e6 : 0 ≤ h₀ ^ 2 / (4 * κ₀) * A₀ := by positivity
    rw [hC]
    linarith only [hup, hlow, e1, e2, e3, e4, e5, e6]

/-- A load less than two gives the bound `M ≤ 10 N` that the concentration estimate
needs. -/
theorem le_ten_mul_of_le_mul {α₀ : ℝ} (hα₀ : α₀ < 2) {N M : ℕ} (h : (M : ℝ) ≤ α₀ * N) :
    M ≤ 10 * N := by
  have h1 : (M : ℝ) ≤ ((10 * N : ℕ) : ℝ) := by
    refine h.trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith only [hα₀]) N.cast_nonneg
  exact_mod_cast h1

/-- **Exponential concentration of the free energy.** For every `ε > 0`, outside an event of
probability at most `K exp (-N / K)`, the free energy `N⁻¹ log Z` is within `ε` of its mean. The
constant `K` depends only on `κ₀, κ₁, h₀, D, ε`: it is uniform in `N`, in `M ≤ 10 N`, in
`κ₀ ≤ κ ≤ κ₁`, in `|h| ≤ h₀` and in the potential `u`. -/
theorem exists_measureReal_abs_shcherbinaTirozzi_freeEnergy_sub_integral_ge_le
    (κ₀ κ₁ h₀ D : ℝ) (hκ₀ : 0 < κ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ), κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ →
      M ≤ 10 * N → 1 ≤ N → (∀ k x, u k x ≤ 0) → (∀ k x, -D * (1 + |x|) ≤ u k x) →
      (∀ k, Differentiable ℝ (u k)) →
      (∀ k x, |deriv (u k) x| ≤ D) →
      ∀ P : Measure ((Fin M → Fin N → ℝ) × (Fin N → ℝ)),
      P = (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1) →
      P.real {d | ε ≤ |(N : ℝ)⁻¹ * Real.log (∫ σ, Real.exp
          (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)) -
        ∫ e, (N : ℝ)⁻¹ * Real.log (∫ σ, Real.exp
          (-shcherbinaTirozziHamiltonian κ h u e.1 e.2 σ)) ∂P|} ≤ K * Real.exp (-N / K) := by
  obtain ⟨K₁, hK₁, hgrow⟩ := exists_abs_shcherbinaTirozzi_freeEnergy_le κ₀ κ₁ h₀ D hκ₀
  obtain ⟨K₂, hK₂, hgrad⟩ := exists_hasDerivAt_shcherbinaTirozzi_freeEnergy_line κ₀ h₀ D hκ₀
  obtain ⟨K₃, hK₃, hmom⟩ := exists_integral_sub_integral_pow_le_of_disorder_gradient K₁ K₂ hK₁ hK₂
  set c : ℝ := min (1 / 4) (ε ^ 2 / (Real.exp 1 * (K₃ + 1))) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨K, hK, hcK⟩ := Real.exists_add_mul_mul_exp_neg_le hc0 (Real.exp_pos 1).le le_rfl
  refine ⟨K, hK,
    fun N M κ h u hκ hκ' hh hM hN hu0 hD hud hD1 P hP => ?_⟩
  subst hP
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hum := (fun k => (hud k).continuous.measurable)
  have hfm : Measurable fun d : (Fin M → Fin N → ℝ) × (Fin N → ℝ) => (N : ℝ)⁻¹ *
      Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)) :=
    ((measurable_shcherbinaTirozziHamiltonian κ h hum).neg.exp.stronglyMeasurable
      |>.integral_prod_right).measurable.log.const_mul _
  refine (measureReal_abs_ge_le_exp_of_integral_pow_le (K := K₃ + 1) (a := 1 / 4) (n := N)
    (by positivity) (by norm_num) hN0 hε fun k hk => ?_).trans ?_
  · have hk4 : 4 * k ≤ N := by
      have : (4 * k : ℝ) ≤ N := by linarith only [hk]
      exact_mod_cast this
    refine (hmom N M k hM hk4 _ hfm
      (fun d => hgrow N M κ h u d.1 d.2 hκ hκ' hh hM hum hu0 hD) (fun d Δ => ?_)).imp_right
      fun h1 => h1.trans (pow_le_pow_left₀ (by positivity) ?_ k)
    · obtain ⟨f', hf', hle⟩ := hgrad N M κ h u d Δ hκ hh hM hN hu0 hD hud hD1
      refine ⟨f', hf', hle.trans ?_⟩
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    · gcongr
      linarith only
  · rw [← hc, sub_eq_add_neg, Real.exp_add]
    simpa only [zero_mul, add_zero, neg_div] using hcK N hN0.le

end SpinGlasses
