/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticPathValue
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TanhSqSqrt
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianTanhAverage
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.LogCoshFourthMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.GaussianHopfield
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.IntegrableActivation
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PartitionLowerBounds
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The Hopfield model with random signs is not given by the Gaussian formula at a small load

For Gaussian patterns, the inverse temperature `b` and the load `α > 0`, the free energy per spin of
the Hopfield model converges to the minimum `P` of `α W(q) + S(q)` over the monotone paths `q` with
`D 0 > 0` (`QuadraticFreeEnergyLimit.lean`). For `b < 1` the limit is the same for patterns of
independent random signs (`GaussianHopfield.lean`). This file shows that this fails for every
`b > 1`: there are `α₀ > 0` and `δ > 0` such that for `0 < α ≤ α₀` the mean free energy per spin
with random signs is at least `P + δ` for all large `N`.

The reason is that the spins can align with one pattern. For one pattern `ξ` of signs this gives the
free energy `log cosh t - t² / (2 b)` per spin, for every `t`. For a Gaussian pattern the same
computation gives `𝔼 log cosh (t G) - t² / (2 b)`, which is strictly smaller. A path `q` that is
constant and slightly larger than `1 - 1 / b` shows that `P` is below the first value if `α` is
small.

The limit for random signs, `b > 1` and small `α` is the replica-symmetric value of the Hopfield
model, see `SpinGlasses.exists_const_tendsto_hopfield_freeEnergy`.

## Main results

* `SpinGlasses.sum_log_cosh_sub_le_perceptronFreeEnergy_half_mul_sq`: the lower bound for the free
  energy by one pattern, for every matrix of patterns.
* `SpinGlasses.exists_forall_add_le_perceptronFreeEnergy_of_abs_eq_one`: the gap `δ` for every
  matrix with one row of signs.
* `SpinGlasses.exists_forall_eventually_add_le_integral_rademacher`: the gap for random signs.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volumes I and II, Chapters 4 and 10, for the
  Hopfield model with random signs.
* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306, Proposition 1.6: the limit for random signs is
  larger than the one for Gaussian patterns if `α < (π - 2)² / (8 π)` and `b` is larger than an
  explicit number that depends on `α`. Corollary 1.5 there is a formula for random signs at every
  temperature and load, see `HopfieldBoundedPatternLimit.lean`.

No source was found for the gap at every `b > 1`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set TauCeti.Probability

namespace SpinGlasses

variable {b : ℝ}

/-- **The free energy of the Hopfield model and one pattern:** for `b > 0`, every matrix `x` of
patterns, every row `a` and every `t`, the free energy per spin is at least
`N⁻¹ ∑ i, log cosh (t x a i) - t² / (2 b)`. -/
theorem sum_log_cosh_sub_le_perceptronFreeEnergy_half_mul_sq {N M : ℕ} (hb : 0 < b)
    (x : Fin M → Fin N → ℝ) (a : Fin M) (t : ℝ) :
    (N : ℝ)⁻¹ * (∑ i, Real.log (Real.cosh (t * x a i))) - t ^ 2 / (2 * b) ≤
      (N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa using by positivity
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h := sum_log_cosh_sub_le_log_sum_exp (fun i => WithLp.toLp 2 fun a => x a i) hb.le
    (fun _ : Fin N => 0) (EuclideanSpace.single a (t / b))
  have e (σ : Fin N → ℤˣ) : b * N / 2 *
      ‖(N : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • WithLp.toLp 2 fun a => x a i‖ ^ 2 =
        b / (2 * N) * ∑ a, (∑ i, ((σ i : ℤ) : ℝ) * x a i) ^ 2 := by
    rw [norm_smul, mul_pow, EuclideanSpace.real_norm_sq_eq]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      norm_inv, Real.norm_natCast]
    field_simp
  simp only [Fintype.card_fin, e, zero_mul, Finset.sum_const_zero, add_zero,
    ← perceptronFreeEnergy_half_mul_sq, EuclideanSpace.inner_single_right] at h
  have := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hN'.le)
  refine le_of_eq_of_le ?_ this
  have hc (i : Fin N) : b * (t / b * x a i) = t * x a i := by field_simp
  simp [mul_sub, hc, div_pow]
  field_simp

/-- For `b > 1` there is a constant path with `D 0 > 0` whose entropy is smaller than
`log cosh t - t² / (2 b)` for some `t`. -/
private theorem exists_const_isingEntropy_lt (hb : 1 < b) : ∃ t c s : ℝ,
    IsMonotonePath 1 (fun _ => c) ∧ 0 < quadraticPathDenom b (fun _ => c) 0 ∧
      isingEntropy (fun _ => c) = s ∧ s < Real.log (Real.cosh t) - t ^ 2 / (2 * b) := by
  have hb0 : 0 < b := one_pos.trans hb
  have hc : 1 - b⁻¹ ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (inv_le_one_of_one_le₀ hb.le), sub_lt_self _ (inv_pos.2 hb0)⟩
  obtain ⟨r, hr, hrc⟩ := exists_integral_tanh_sq_sqrt_eq hc
  have hr0 : 0 < r := (sub_pos.2 (inv_lt_one_of_one_lt₀ hb)).trans_le hr
  -- the entropy at `c = 𝔼 tanh² (z √r)` is a continuous function of `r`
  have hΨ : Continuous fun r => ∫ x, Real.log (Real.cosh (√r * x)) ∂gaussianReal 0 1 -
      r * (1 - ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) / 2 :=
    continuous_integral_log_cosh_sqrt.sub ((continuous_id.mul
      (continuous_const.sub (continuous_integral_tanh_sq_sqrt (gaussianReal 0 1)))).div_const 2)
  have hlt : ∫ x, Real.log (Real.cosh (√r * x)) ∂gaussianReal 0 1 -
      r * (1 - ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) / 2 <
        Real.log (Real.cosh √r) - √r ^ 2 / (2 * b) := by
    have e : r * (1 - (1 - b⁻¹)) / 2 = √r ^ 2 / (2 * b) := by
      rw [Real.sq_sqrt hr0.le]
      field_simp
      ring
    rw [hrc, e]
    simpa using integral_log_cosh_mul_add_gaussianReal_lt (Real.sqrt_pos.2 hr0) le_rfl
  obtain ⟨r', hr', hrr'⟩ := ((hΨ.tendsto r).eventually_lt_const hlt |>.filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi r))).exists
  have hr'0 : 0 ≤ r' := hr0.le.trans (le_of_lt hrr')
  have hcr' := strictMonoOn_integral_tanh_sq_sqrt hr0.le hr'0 hrr'
  simp only [hrc] at hcr'
  have hq : IsMonotonePath 1 fun _ : ℝ => ∫ z, Real.tanh (z * √r') ^ 2 ∂gaussianReal 0 1 :=
    .const ⟨hc.1.trans hcr'.le, (integral_tanh_sq_sqrt_lt_one hr'0).le⟩
  refine ⟨√r, _, _, hq, ?_, isingEntropy_const_eq_integral hr'0 rfl, hr'⟩
  rw [hq.quadraticPathDenom_zero]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  have := mul_lt_mul_of_pos_left hcr' hb0
  rw [mul_sub, mul_inv_cancel₀ hb0.ne'] at this
  linarith

/-- For `b > 1` and a small load, the lower bounds `P` of `α W(q) + S(q)` are smaller than
`log cosh t - t² / (2 b)` for some `t`, with a gap `δ` that does not depend on the load. -/
private theorem exists_forall_add_le_log_cosh_sub (hb : 1 < b) :
    ∃ t : ℝ, ∃ α₀ > 0, ∃ δ > 0, ∀ α ∈ Icc 0 α₀, ∀ P : ℝ,
      (∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom b p 0 →
        (P : EReal) ≤ ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p) →
      P + δ ≤ Real.log (Real.cosh t) - t ^ 2 / (2 * b) := by
  obtain ⟨t, c, s, hq, hq0, hs, hst⟩ := exists_const_isingEntropy_lt hb
  set V := Real.log (Real.cosh t) - t ^ 2 / (2 * b)
  set w := quadraticPathValue b fun _ : ℝ => c
  have hd : 0 < V - s := sub_pos.2 hst
  refine ⟨t, (V - s) / (2 * (|w| + 1)), by positivity, (V - s) / 2, half_pos hd,
    fun α hα P hP => ?_⟩
  have h := hP _ hq hq0
  rw [hs, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  have h1 : α * w ≤ (V - s) / 2 := by
    calc α * w ≤ α * (|w| + 1) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self w]) hα.1
      _ ≤ (V - s) / (2 * (|w| + 1)) * (|w| + 1) := by gcongr; exact hα.2
      _ = _ := by field_simp
  linarith

/-- **One pattern of signs is enough for the gap:** for `b > 1` there are `α₀ > 0` and `δ > 0` with
the following property. Let `0 ≤ α ≤ α₀`, and let `P` be a lower bound of `α W(q) + S(q)` for the
monotone paths `q` with `D 0 > 0`, for example the limit for Gaussian patterns. Then the free energy
per spin is at least `P + δ` for all `N ≥ 1`, all `M` and every matrix of patterns with a row whose
entries are signs. -/
theorem exists_forall_add_le_perceptronFreeEnergy_of_abs_eq_one (hb : 1 < b) :
    ∃ α₀ > 0, ∃ δ > 0, ∀ α ∈ Icc 0 α₀, ∀ P : ℝ,
      (∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom b p 0 →
        (P : EReal) ≤ ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p) →
      ∀ {N M : ℕ}, N ≠ 0 → ∀ (x : Fin M → Fin N → ℝ) (a : Fin M), (∀ i, |x a i| = 1) →
        P + δ ≤ (N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x := by
  obtain ⟨t, α₀, hα₀, δ, hδ, h⟩ := exists_forall_add_le_log_cosh_sub hb
  refine ⟨α₀, hα₀, δ, hδ, fun α hα P hP N M hN x a hx => (h α hα P hP).trans ?_⟩
  refine le_trans (le_of_eq ?_)
    (sum_log_cosh_sub_le_perceptronFreeEnergy_half_mul_sq (one_pos.trans hb) x a t)
  have e (i : Fin N) : Real.cosh (t * x a i) = Real.cosh t := by
    rcases (abs_eq zero_le_one).1 (hx i) with h | h <;> simp [h]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN)]

/-- **The Gaussian formula is false for random signs at a small load:** for `b > 1` there are
`α₀ > 0` and `δ > 0` with the following property. Let `0 < α ≤ α₀`, let `M N / N → α`, and let `P`
be a lower bound of `α W(q) + S(q)` for the monotone paths `q` with `D 0 > 0`. The limit for
Gaussian patterns is such a number. Then the mean free energy per spin of the Hopfield model with
independent random signs is at least `P + δ` for all large `N`, so it does not converge to `P`. -/
theorem exists_forall_eventually_add_le_integral_rademacher (hb : 1 < b) :
    ∃ α₀ > 0, ∃ δ > 0, ∀ α ∈ Ioc 0 α₀, ∀ P : ℝ,
      (∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom b p 0 →
        (P : EReal) ≤ ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p) →
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) → ∀ᶠ N : ℕ in atTop,
        P + δ ≤ (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
          ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N =>
            rademacherMeasure) := by
  obtain ⟨α₀, hα₀, δ, hδ, h⟩ := exists_forall_add_le_perceptronFreeEnergy_of_abs_eq_one hb
  refine ⟨α₀, hα₀, δ, hδ, fun α hα P hP M hM => ?_⟩
  filter_upwards [hM.eventually_const_lt hα.1, eventually_ne_atTop 0] with N hN hN0
  have hM0 : 0 < M N := Nat.pos_of_ne_zero fun e => by simp [e] at hN
  have hx : ∀ᵐ x ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N =>
      rademacherMeasure), ∀ a i, |x a i| = 1 :=
    Measure.ae_pi_of_ae (p := fun _ (y : Fin N → ℝ) => ∀ i, |y i| = 1) fun _ =>
      Measure.ae_pi_of_ae (p := fun _ y => |y| = 1) fun _ =>
        ae_eq_one_or_eq_neg_one_rademacherMeasure.mono fun y hy =>
          (abs_eq zero_le_one).2 hy
  have hi : Integrable (perceptronFreeEnergy fun y => b / 2 * y ^ 2)
      (Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N =>
        rademacherMeasure) :=
    integrable_perceptronFreeEnergy_of_ae_abs_le (by fun_prop) fun _ _ =>
      ae_mem_Icc_rademacherMeasure.mono fun _ h => abs_le.2 h
  rw [← integral_const_mul]
  refine le_of_eq_of_le (by simp) (integral_mono_ae (integrable_const (P + δ))
    (hi.const_mul _) ?_)
  filter_upwards [hx] with x hx
  exact h α (Ioc_subset_Icc_self hα) P hP hN0 x ⟨0, hM0⟩ (hx _)

end SpinGlasses
