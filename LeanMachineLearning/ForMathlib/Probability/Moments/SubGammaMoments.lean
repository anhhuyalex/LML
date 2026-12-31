/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.QuantileTail
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Sub-gamma variables and even moments

Sub-gamma variables are characterized, up to constants, by the growth of their even moments.

* If `P (|X| > √(2 v t) + c t) ≤ A exp (-t)` for all `t > 0`, then
  `E X^(2q) ≤ (A / 2) (q! (8 v)^q + (2q)! (2 c)^(2q))` for all `q ≥ 1`.
* If `E X ≤ 0` and `E X^(2q) ≤ q! A^q + (2q)! B^(2q)` for all `q ≥ 1`, then `X` is sub-gamma on the
  right with variance factor `4 (A + B²)` and scale parameter `2 B`.

The first statement compares the tail with that of the exponential law, and has `2 c` in place of
the `4 c` of the source. The second one does not use symmetrization. By the pointwise inequality
`exp x ≤ x + cosh² x`, the moment generating function at `t` is at most `(1 + E cosh (2 t X)) / 2`,
and this is a series of even moments.

## Main results

* `ProbabilityTheory.integrable_and_integral_pow_two_mul_le_of_measureReal_gt_sqrt_add_le`
* `ProbabilityTheory.integrable_and_integral_pow_two_mul_le_of_hasSubgammaMGF`
* `ProbabilityTheory.hasSubgammaMGF_of_integral_pow_two_mul_le`
* `ProbabilityTheory.exp_lt_exp_add_of_symmetrization_bound`: a gap in the printed proof

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 2.3.
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Nat Topology

/-- The exponential function is at most the sum of the identity and the square of the hyperbolic
cosine. -/
theorem Real.exp_le_add_cosh_sq (x : ℝ) : exp x ≤ x + cosh x ^ 2 := by
  have h1 := cosh_eq x
  nlinarith [add_one_le_exp (-x), sq_nonneg (cosh x - 1)]

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- **Even moments from a sub-gamma tail.** If `P (|X| > √(2 v t) + c t) ≤ A exp (-t)` for all
`t > 0`, then `X^(2q)` is integrable with `E X^(2q) ≤ (A / 2) (q! (8 v)^q + (2q)! (2 c)^(2q))` for
all `q ≥ 1`. For a bound `exp (-t)` for each of the two tails, `A = 2`. -/
theorem integrable_and_integral_pow_two_mul_le_of_measureReal_gt_sqrt_add_le [IsFiniteMeasure μ]
    (hX : AEMeasurable X μ) {v c : ℝ≥0} {A : ℝ}
    (htail : ∀ t, 0 < t → μ.real {ω | √(2 * v * t) + c * t < |X ω|} ≤ A * exp (-t)) {q : ℕ}
    (hq : q ≠ 0) :
    Integrable (fun ω ↦ X ω ^ (2 * q)) μ ∧
      ∫ ω, X ω ^ (2 * q) ∂μ ≤ A / 2 * (q ! * (8 * v) ^ q + (2 * q)! * (2 * c) ^ (2 * q)) := by
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left (measureReal_nonneg.trans (htail 1 one_pos))
    (exp_pos _)
  set h : ℝ → ℝ := fun t ↦ (√(2 * v * t) + c * t) ^ (2 * q)
  have hhc : Continuous h := by fun_prop
  have hh0 (t : ℝ) : 0 ≤ h t := (even_two_mul q).pow_nonneg _
  -- Convexity separates the two parts of the quantile function.
  let G : ℝ → ℝ := fun t ↦ 2 ^ (2 * q - 1) * (2 * v) ^ q * (t ^ q * exp (-(1 * t))) +
    2 ^ (2 * q - 1) * c ^ (2 * q) * (t ^ (2 * q) * exp (-(1 * t)))
  have hGi (n : ℕ) (a : ℝ) : IntegrableOn (fun t ↦ a * (t ^ n * exp (-(1 * t)))) (Ioi 0) :=
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n one_pos).const_mul a
  have hGv (n : ℕ) (a : ℝ) : ∫ t in Ioi 0, a * (t ^ n * exp (-(1 * t))) = a * n ! := by
    rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi n one_pos, one_pow, div_one]
  have hG : IntegrableOn G (Ioi 0) := (hGi q _).add (hGi (2 * q) _)
  have hle (t : ℝ) (ht : 0 < t) : h t * exp (-t) ≤ G t := by
    have h1 := add_pow_le (sqrt_nonneg (2 * v * t)) (by positivity : 0 ≤ (c : ℝ) * t) (2 * q)
    rw [pow_mul √_, sq_sqrt (by positivity), mul_pow (2 * (v : ℝ)), mul_pow (c : ℝ)] at h1
    calc h t * exp (-t) ≤ 2 ^ (2 * q - 1) * ((2 * v) ^ q * t ^ q + c ^ (2 * q) * t ^ (2 * q)) *
          exp (-t) := by gcongr
      _ = G t := by simp only [G, one_mul]; ring
  have hint : IntegrableOn (fun t ↦ h t * exp (-t)) (Ioi 0) := by
    refine hG.mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun t ht ↦ ?_))
    rw [norm_of_nonneg (mul_nonneg (hh0 t) (exp_pos _).le)]
    exact hle t ht
  obtain ⟨hi, hb⟩ := integrable_and_integral_le_mul_integral_mul_exp_neg (h := h)
    (hX.pow_const (2 * q)) (ae_of_all _ fun ω ↦ (even_two_mul q).pow_nonneg _)
    (fun t _ ↦ hh0 t) (fun ε hε ↦ by
      have h0 : Tendsto h (𝓝[>] 0) (𝓝 0) :=
        (hhc.tendsto' 0 0 (by simp [h, hq])).mono_left nhdsWithin_le_nhds
      obtain ⟨t, ht, ht0⟩ := ((h0.eventually_lt_const hε).and self_mem_nhdsWithin).exists
      exact ⟨t, ht0, ht.le⟩) hint (A := A) fun t ht ↦ by
        refine (measureReal_mono (ofPred_subset_ofPred.2 fun ω hω ↦ ?_)).trans (htail t ht)
        rw [← (even_two_mul q).pow_abs (X ω)] at hω
        exact lt_of_pow_lt_pow_left₀ _ (abs_nonneg _) hω
  refine ⟨hi, hb.trans ?_⟩
  have h2 := setIntegral_mono_on hint hG measurableSet_Ioi hle
  refine (mul_le_mul_of_nonneg_left h2 hA).trans_eq ?_
  rw [integral_add (hGi q _) (hGi (2 * q) _), hGv, hGv]
  have h3 : (2 : ℝ) ^ (2 * q - 1) = 4 ^ q / 2 := by
    rw [eq_div_iff two_ne_zero, ← pow_succ, Nat.sub_add_cancel (by omega), pow_mul]
    norm_num
  have h4 : (8 * (v : ℝ)) ^ q = 4 ^ q * (2 * v) ^ q := by rw [← mul_pow]; ring
  have h5 : (2 * (c : ℝ)) ^ (2 * q) = 4 ^ q * c ^ (2 * q) := by
    rw [mul_pow, pow_mul 2]
    norm_num
  rw [h3, h4, h5]
  ring

/-- **Even moments of a sub-gamma variable.** If `X` is sub-gamma on both sides with variance factor
`v` and scale parameter `c`, then `E X^(2q) ≤ q! (8 v)^q + (2q)! (2 c)^(2q)` for all `q ≥ 1`. -/
theorem integrable_and_integral_pow_two_mul_le_of_hasSubgammaMGF {v c : ℝ≥0}
    (h : TauCeti.HasSubgammaMGF X v c μ) (h' : TauCeti.HasSubgammaMGF (fun ω ↦ -X ω) v c μ) {q : ℕ}
    (hq : q ≠ 0) :
    Integrable (fun ω ↦ X ω ^ (2 * q)) μ ∧
      ∫ ω, X ω ^ (2 * q) ∂μ ≤ q ! * (8 * v) ^ q + (2 * q)! * (2 * c) ^ (2 * q) := by
  have := h.isFiniteMeasure
  have := integrable_and_integral_pow_two_mul_le_of_measureReal_gt_sqrt_add_le h.aemeasurable
    (v := v) (c := c) (A := 2) (fun t _ ↦ ?_) hq
  · simpa only [div_self (two_ne_zero' ℝ), one_mul] using this
  · have hset : {ω | √(2 * v * t) + c * t < |X ω|} =
        {ω | √(2 * v * t) + c * t < X ω} ∪ {ω | √(2 * v * t) + c * t < -X ω} := by
      ext ω
      exact lt_abs (a := √(2 * v * t) + c * t) (b := X ω)
    rw [hset, two_mul (exp (-t))]
    exact (measureReal_union_le _ _).trans
      (add_le_add (h.measureReal_gt_sqrt_add_le t) (h'.measureReal_gt_sqrt_add_le t))

/-- `2^n (n!)² ≤ (2n)!`. -/
private theorem two_pow_mul_factorial_sq_le (n : ℕ) : 2 ^ n * n ! * n ! ≤ (2 * n)! := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ (2 * n + 1),
      Nat.factorial_succ (2 * n), Nat.factorial_succ n]
    calc 2 ^ (n + 1) * ((n + 1) * n !) * ((n + 1) * n !)
        = (2 * n + 1 + 1) * ((n + 1) * (2 ^ n * n ! * n !)) := by ring
      _ ≤ (2 * n + 1 + 1) * ((2 * n + 1) * (2 * n)!) := by gcongr; omega

/-- The integral of `cosh (a X)` under bounds for the even moments of `X`. -/
private theorem lintegral_cosh_mul_le [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) {A B : ℝ≥0}
    (hi : ∀ q : ℕ, q ≠ 0 → Integrable (fun ω ↦ X ω ^ (2 * q)) μ)
    (hm : ∀ q : ℕ, q ≠ 0 → ∫ ω, X ω ^ (2 * q) ∂μ ≤ q ! * A ^ q + (2 * q)! * B ^ (2 * q)) {a : ℝ}
    (ha : 0 ≤ a) (haB : a * B < 1) :
    ∫⁻ ω, ENNReal.ofReal (cosh (a * X ω)) ∂μ ≤
      ENNReal.ofReal (exp (a ^ 2 * A / 2) + (a * B) ^ 2 / (1 - (a * B) ^ 2)) := by
  set x : ℝ := a ^ 2 * A / 2
  set y : ℝ := (a * B) ^ 2
  have hy : y < 1 := pow_lt_one₀ (by positivity) haB two_ne_zero
  let u : ℕ → ℝ := fun n ↦ x ^ n / n ! + (y ^ n - if n = 0 then 1 else 0)
  have hu : HasSum u (exp x + ((1 - y)⁻¹ - 1)) := by
    refine .add ?_ ((hasSum_geometric_of_lt_one (by positivity) hy).sub (hasSum_ite_eq 0 1))
    simpa only [exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have hu0 (n : ℕ) : 0 ≤ u n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [u]
    · simp only [u, ite_eq_right hn, sub_zero]
      positivity
  have hval : exp x + ((1 - y)⁻¹ - 1) = exp x + y / (1 - y) := by
    have : 1 - y ≠ 0 := by linarith
    field_simp
    ring
  have hmap := TauCeti.lintegral_ofReal_cosh_mul_eq_tsum (μ.map X) a
  rw [lintegral_map' (by fun_prop) hX] at hmap
  rw [hmap, ← hval, ← hu.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hu0 hu.summable]
  refine tsum_le_tsum fun n ↦ ?_
  rw [lintegral_map' (by fun_prop) hX]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [u]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi n hn)
    (ae_of_all _ fun ω ↦ (even_two_mul n).pow_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hm n hn) (by positivity)).trans ?_)
  have hf : (2 : ℝ) ^ n * n ! * n ! ≤ (2 * n)! := by exact_mod_cast two_pow_mul_factorial_sq_le n
  have h1 : (n ! : ℝ) / (2 * n)! ≤ 1 / (2 ^ n * n !) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  simp only [u, ite_eq_right hn, sub_zero]
  calc a ^ (2 * n) / (2 * n)! * (n ! * A ^ n + (2 * n)! * B ^ (2 * n))
      = a ^ (2 * n) * A ^ n * (n ! / (2 * n)!) + (a * B) ^ (2 * n) := by
        rw [mul_pow a (B : ℝ)]
        field_simp
    _ ≤ a ^ (2 * n) * A ^ n * (1 / (2 ^ n * n !)) + (a * B) ^ (2 * n) := by gcongr
    _ = x ^ n / n ! + y ^ n := by
        simp only [x, y, ← pow_mul, div_pow, mul_pow]
        field_simp

/-- The exponent in the moment generating function bound, for `x = 2 A t²` and `y = 4 B² t²`. -/
private theorem subgamma_exponent_le {A B : ℝ≥0} {t : ℝ} (ht : 0 ≤ t) (hBt : 2 * B * t < 1) :
    (2 * t) ^ 2 * A / 2 + (2 * t * B) ^ 2 / (1 - (2 * t * B) ^ 2) / 2 ≤
      4 * (A + B ^ 2) * t ^ 2 / (2 * (1 - 2 * B * t)) := by
  have hs : 0 < 1 - 2 * B * t := by linarith
  have hx : (2 * t) ^ 2 * A / 2 ≤ (2 * t) ^ 2 * A / 2 / (1 - 2 * B * t) :=
    le_div_self (by positivity) hs (by nlinarith [mul_nonneg B.coe_nonneg ht])
  have hy : (2 * t * B) ^ 2 / (1 - (2 * t * B) ^ 2) ≤ (2 * t * B) ^ 2 / (1 - 2 * B * t) := by
    gcongr
    nlinarith [mul_nonneg B.coe_nonneg ht]
  calc _ ≤ (2 * t) ^ 2 * A / 2 / (1 - 2 * B * t) + (2 * t * B) ^ 2 / (1 - 2 * B * t) / 2 := by
        gcongr
    _ = _ := by field_simp; ring

/-- **Sub-gamma variables from even moments.** Let `μ` be a probability measure and let `X` have
mean at most zero. If `E X^(2q) ≤ q! A^q + (2q)! B^(2q)` for all integers `q ≥ 1`, then `X` is
sub-gamma on the right with variance factor `4 (A + B²)` and scale parameter `2 B`. -/
theorem hasSubgammaMGF_of_integral_pow_two_mul_le [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (h0 : ∫ ω, X ω ∂μ ≤ 0) {A B : ℝ≥0}
    (hi : ∀ q : ℕ, q ≠ 0 → Integrable (fun ω ↦ X ω ^ (2 * q)) μ)
    (hm : ∀ q : ℕ, q ≠ 0 → ∫ ω, X ω ^ (2 * q) ∂μ ≤ q ! * A ^ q + (2 * q)! * B ^ (2 * q)) :
    TauCeti.HasSubgammaMGF X (4 * (A + B ^ 2)) (2 * B) μ := by
  refine TauCeti.hasSubgammaMGF_iff.2 fun t ht hct ↦ ?_
  push_cast at hct ⊢
  have hX1 : Integrable X μ := by
    refine MemLp.integrable one_le_two ((memLp_two_iff_integrable_sq hX.aestronglyMeasurable).2 ?_)
    simpa using hi 1 one_ne_zero
  have hle := lintegral_cosh_mul_le hX hi hm (a := 2 * t) (by positivity) (by linarith)
  have hcm : AEStronglyMeasurable (fun ω ↦ cosh (2 * t * X ω)) μ :=
    (continuous_cosh.measurable.comp_aemeasurable (hX.const_mul _)).aestronglyMeasurable
  have hcosh : Integrable (fun ω ↦ cosh (2 * t * X ω)) μ := ⟨hcm,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ (cosh_pos _).le)).2
      (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  have hB : 0 < 1 - (2 * t * B) ^ 2 := by
    rw [sub_pos]
    exact pow_lt_one₀ (by positivity) (by linarith) two_ne_zero
  rw [← ofReal_integral_eq_lintegral_ofReal hcosh (ae_of_all _ fun ω ↦ (cosh_pos _).le),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  -- The pointwise inequality `exp x ≤ x + (1 + cosh (2 x)) / 2`.
  have hpt (ω : Ω) : exp (t * X ω) ≤ t * X ω + (1 + cosh (2 * t * X ω)) / 2 := by
    have h1 := exp_le_add_cosh_sq (t * X ω)
    have h2 := cosh_two_mul (t * X ω)
    have h3 := cosh_sq (t * X ω)
    rw [← mul_assoc] at h2
    linarith
  have hhalf : Integrable (fun ω ↦ (1 + cosh (2 * t * X ω)) / 2) μ :=
    ((integrable_const 1).add hcosh).div_const 2
  have hdom : Integrable (fun ω ↦ t * X ω + (1 + cosh (2 * t * X ω)) / 2) μ :=
    (hX1.const_mul t).add hhalf
  have hexp : Integrable (fun ω ↦ exp (t * X ω)) μ :=
    hdom.mono' (measurable_exp.comp_aemeasurable (hX.const_mul t)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ (norm_of_nonneg (exp_pos _).le).trans_le (hpt ω))
  refine ⟨hexp, (integral_mono hexp hdom hpt).trans ?_⟩
  rw [integral_add (hX1.const_mul t) hhalf, integral_const_mul, integral_div,
    integral_add (integrable_const 1) hcosh]
  simp only [integral_const, probReal_univ, one_smul]
  set x : ℝ := (2 * t) ^ 2 * A / 2
  set y : ℝ := (2 * t * B) ^ 2
  have hx : 1 ≤ exp x := one_le_exp (by positivity)
  have hy : 0 ≤ y / (1 - y) := by positivity
  calc t * ∫ ω, X ω ∂μ + (1 + ∫ ω, cosh (2 * t * X ω) ∂μ) / 2
      ≤ exp x + y / (1 - y) / 2 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos ht h0]
    _ ≤ exp x * (1 + y / (1 - y) / 2) := by nlinarith
    _ ≤ exp x * exp (y / (1 - y) / 2) := by
        gcongr
        linarith [add_one_le_exp (y / (1 - y) / 2)]
    _ ≤ _ := by
        rw [← exp_add]
        exact exp_le_exp.2 (subgamma_exponent_le ht hct)

/-- **The last step of the printed proof fails.** The proof in the source bounds the moment
generating function by `exp (2 A t²) + 4 B² t² / (1 - 2 B t)` and concludes the bound
`exp (4 (A + B²) t² / (2 (1 - 2 B t)))`. For `A = B = 1` and `t = 1 / 10` the first number is
larger. The theorem itself holds, see `hasSubgammaMGF_of_integral_pow_two_mul_le`. -/
theorem exp_lt_exp_add_of_symmetrization_bound :
    exp (4 * (1 + 1 ^ 2) * (1 / 10) ^ 2 / (2 * (1 - 2 * 1 * (1 / 10)))) <
      exp (2 * 1 * (1 / 10) ^ 2) + 4 * 1 ^ 2 * (1 / 10) ^ 2 / (1 - 2 * 1 * (1 / 10)) := by
  have h1 := add_one_le_exp (-(1 / 20) : ℝ)
  have h2 := add_one_le_exp (2 * 1 * (1 / 10) ^ 2 : ℝ)
  have h3 : exp (1 / 20 : ℝ) * exp (-(1 / 20)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  rw [show (4 * (1 + 1 ^ 2) * (1 / 10) ^ 2 / (2 * (1 - 2 * 1 * (1 / 10))) : ℝ) = 1 / 20 by
    norm_num]
  nlinarith [exp_pos (1 / 20 : ℝ)]

end ProbabilityTheory
