/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Function.Lp.Order
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Tilted
import TauCeti.Probability.Quantile
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A lower bound for the variance of the maximum of independent Gaussian variables

If a random variable is at most `a` with probability `p` and at least `b ≥ a` with probability `q`,
its variance is at least `p q (b - a)²`. For the maximum of `n` independent standard Gaussian
variables take for `a` the point with tail `1 / (2n)`, and `b = a + h` with
`h = (2 log (4n)) ^ (-1/2)`. The tail at `b` is still at least a constant over `n`, so `p` and `q`
are bounded below. Hence the variance of the maximum is at least a constant over `log n`, which is
the order of the upper bound in `ProbabilityTheory.variance_iSup_stdGaussian_le`.

## Main results

* `ProbabilityTheory.measureReal_mul_measureReal_mul_sq_le_variance`: the variance bound.
* `ProbabilityTheory.exp_mul_measureReal_Icc_le_measureReal_gaussianReal_Ici`: the Gaussian tail at
  `u + h` against the Gaussian mass of `[u, K]`.
* `ProbabilityTheory.pow_mul_one_sub_pow_mul_sq_le_variance_iSup_pi`: the maximum of independent
  variables with any common law.
* `ProbabilityTheory.inv_log_le_variance_iSup_stdGaussian`: the variance of the maximum is at
  least `1 / (100 log (4n))`.

## References

* R. van Handel, *Probability in High Dimension*, Example 8.20.
-/

public section

open MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- **A lower bound for the variance**: if `a ≤ b`, then
`P(X ≤ a) P(X ≥ b) (b - a)² ≤ Var X`. -/
theorem measureReal_mul_measureReal_mul_sq_le_variance {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) {a b : ℝ}
    (hab : a ≤ b) :
    P.real {ω | X ω ≤ a} * P.real {ω | b ≤ X ω} * (b - a) ^ 2 ≤ Var[X; P] := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [variance_nonneg]
  set p := P.real {ω | X ω ≤ a}
  set q := P.real {ω | b ≤ X ω}
  set m := ∫ ω, X ω ∂P
  have hA : NullMeasurableSet {ω | X ω ≤ a} P := nullMeasurableSet_le hX.aemeasurable (by fun_prop)
  have hB : NullMeasurableSet {ω | b ≤ X ω} P := nullMeasurableSet_le (by fun_prop) hX.aemeasurable
  have hpq : p + q ≤ 1 := by
    rw [← measureReal_union₀ hB (Disjoint.aedisjoint (disjoint_left.2 fun ω h h' ↦
      (h.trans_lt hab).not_ge h'))]
    exact measureReal_le_one
  have hp : 0 ≤ p := measureReal_nonneg
  have hq : 0 ≤ q := measureReal_nonneg
  have hi (s : Set Ω) (hs : NullMeasurableSet s P) (c : ℝ) :
      Integrable (s.indicator fun _ ↦ c) P := (integrable_const c).indicator₀ hs
  have hind (s : Set Ω) (hs : NullMeasurableSet s P) (c : ℝ) :
      P.real s * c = ∫ ω, s.indicator (fun _ ↦ c) ω ∂P := by
    rw [integral_indicator₀ hs, setIntegral_const, smul_eq_mul]
  have hle : p * max (m - a) 0 ^ 2 + q * max (b - m) 0 ^ 2 ≤ Var[X; P] := by
    rw [variance_eq_integral hX.aemeasurable, hind _ hA, hind _ hB,
      ← integral_add (hi _ hA _) (hi _ hB _)]
    refine integral_mono ((hi _ hA _).add (hi _ hB _))
      (hX.sub (memLp_const m)).integrable_sq fun ω ↦ ?_
    by_cases h1 : X ω ≤ a
    · have h2 : ¬ b ≤ X ω := (h1.trans_lt hab).not_ge
      simp only [indicator, mem_ofPred_eq, h1, h2, ite_true, ite_false, add_zero]
      rw [← neg_sq (X ω - m)]
      rcases max_cases (m - a) 0 with h | h <;> rw [h.1] <;> nlinarith [h.2]
    · by_cases h2 : b ≤ X ω
      · simp only [indicator, mem_ofPred_eq, h1, h2, ite_true, ite_false, zero_add]
        rcases max_cases (b - m) 0 with h | h <;> rw [h.1] <;> nlinarith [h.2]
      · simpa [indicator, h1, h2] using sq_nonneg (X ω - m)
  refine le_trans ?_ hle
  set s := max (m - a) 0
  set t := max (b - m) 0
  have hs : 0 ≤ s := le_max_right _ _
  have ht : 0 ≤ t := le_max_right _ _
  have hst : b - a ≤ s + t := by linarith [le_max_left (m - a) 0, le_max_left (b - m) 0]
  calc p * q * (b - a) ^ 2
    _ ≤ p * q * (s + t) ^ 2 := by gcongr
    _ ≤ (p + q) * (p * s ^ 2 + q * t ^ 2) := by nlinarith [sq_nonneg (p * s - q * t)]
    _ ≤ p * s ^ 2 + q * t ^ 2 := mul_le_of_le_one_left (by positivity) hpq

/-- **The Gaussian tail after a shift**: for `h ≥ 0`, the standard Gaussian mass of `[u + h, ∞)` is
at least `exp (-(K h + h² / 2))` times the mass of `[u, K]`. -/
theorem exp_mul_measureReal_Icc_le_measureReal_gaussianReal_Ici {h : ℝ} (hh : 0 ≤ h) (u K : ℝ) :
    Real.exp (-(K * h + h ^ 2 / 2)) * (gaussianReal 0 1).real (Icc u K) ≤
      (gaussianReal 0 1).real (Ici (u + h)) := by
  have hint : Integrable (fun x ↦ Real.exp (-h * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal _
  have hshift : (gaussianReal 0 1).real (Ici (u + h)) =
      ∫ x in Ici u, Real.exp (-h * x - h ^ 2 / 2) ∂gaussianReal 0 1 := by
    have h1 : (gaussianReal 0 1).tilted (-h * ·) = (gaussianReal 0 1).map (· + -h) := by
      rw [gaussianReal_tilted_mul, gaussianReal_map_add_const]
      simp
    have h2 : (gaussianReal 0 1).real (Ici (u + h)) =
        ((gaussianReal 0 1).tilted (-h * ·)).real (Ici u) := by
      rw [h1, map_measureReal_apply (by fun_prop) measurableSet_Ici]
      congr 1
      ext x
      simp [← sub_eq_add_neg]
    rw [h2, measureReal_def, tilted_apply_eq_ofReal_integral' _ measurableSet_Ici,
      ENNReal.toReal_ofReal (by positivity)]
    simp_rw [integral_exp_mul_gaussianReal]
    simp [Real.exp_sub]
  have hint' : Integrable (fun x ↦ Real.exp (-h * x - h ^ 2 / 2)) (gaussianReal 0 1) := by
    simpa only [Real.exp_sub] using hint.div_const _
  rw [hshift, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  refine (setIntegral_mono_on integrableOn_const hint'.integrableOn measurableSet_Icc
    fun x hx ↦ Real.exp_le_exp.2 ?_).trans (setIntegral_mono_set hint'.integrableOn
      (.of_forall fun x ↦ (Real.exp_pos _).le) (.of_forall fun _ hx ↦ hx.1))
  nlinarith [mul_le_mul_of_nonneg_left hx.2 hh]

/-- **The variance of the maximum of independent variables from below**: if `X₁, …, Xₙ` are
independent with law `μ` and `a ≤ b`, the variance of their maximum is at least
`μ (-∞, a] ^ n (1 - μ (-∞, b) ^ n) (b - a)²`. -/
theorem pow_mul_one_sub_pow_mul_sq_le_variance_iSup_pi {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {a b : ℝ} (hab : a ≤ b) :
    μ.real (Iic a) ^ Fintype.card ι * (1 - μ.real (Iio b) ^ Fintype.card ι) * (b - a) ^ 2 ≤
      Var[fun x ↦ ⨆ i, x i; Measure.pi fun _ : ι ↦ μ] := by
  have hX : MemLp (fun x : ι → ℝ ↦ ⨆ i, x i) 2 (Measure.pi fun _ ↦ μ) := by
    have h := memLp_finset_sup' (Finset.univ_nonempty (α := ι)) (p := 2)
      (f := fun i (x : ι → ℝ) ↦ x i) fun i _ ↦
        hμ.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ μ) i)
    refine h.ae_eq (.of_forall fun x ↦ ?_)
    simp [Finset.sup'_univ_eq_ciSup]
  have h1 : {x : ι → ℝ | ⨆ i, x i ≤ a} = univ.pi fun _ ↦ Iic a := by
    ext x
    simp only [mem_ofPred_eq, ciSup_le_iff (finite_range x).bddAbove, mem_univ_pi, mem_Iic]
  have h2 : {x : ι → ℝ | b ≤ ⨆ i, x i} = (univ.pi fun _ ↦ Iio b)ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_univ_pi, mem_Iio, not_forall, not_lt]
    exact ⟨fun h ↦ (exists_eq_ciSup_of_finite (f := x)).imp fun i hi ↦ h.trans_eq hi.symm,
      fun ⟨i, hi⟩ ↦ hi.trans (le_ciSup (finite_range x).bddAbove i)⟩
  have hpi (s : Set ℝ) : (Measure.pi fun _ : ι ↦ μ).real (univ.pi fun _ ↦ s) =
      μ.real s ^ Fintype.card ι := by
    simp [measureReal_def, Measure.pi_pi]
  have h := measureReal_mul_measureReal_mul_sq_le_variance hX hab
  have hc := probReal_compl_eq_one_sub (μ := Measure.pi fun _ : ι ↦ μ)
    (.univ_pi fun _ ↦ measurableSet_Iio (a := b))
  rw [h1, h2, hc] at h
  simpa only [hpi] using h

private theorem exp_neg_three_halves_ge : 22 / 100 ≤ Real.exp (-(3 / 2)) := by
  have h : Real.exp (3 / 2) ≤ 9 / 2 := by
    refine (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) two_ne_zero).1 ?_
    rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (3 / 2) = (3 : ℕ) * 1 by norm_num,
      Real.exp_natCast_mul]
    calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := by gcongr; exact Real.exp_one_lt_d9.le
      _ ≤ (9 / 2) ^ 2 := by norm_num
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  linarith

/-- For `n ≥ 1` and `K = √(2 log (4 n))` there is a point `u` whose Gaussian tail is `1 / (2 n)`,
and the tail at `u + K⁻¹` is still at least `11 / (200 n)`. -/
private theorem exists_gaussianReal_tail_bounds {n K : ℝ} (hn : 1 ≤ n)
    (hK : K = √(2 * Real.log (4 * n))) :
    ∃ u, (gaussianReal 0 1).real (Iic u) = 1 - 1 / (2 * n) ∧
      11 / (200 * n) ≤ (gaussianReal 0 1).real (Ici (u + K⁻¹)) := by
  have hn0 : 0 < n := one_pos.trans_le hn
  have hlog : 1 ≤ Real.log (4 * n) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hK2 : K ^ 2 = 2 * Real.log (4 * n) := hK ▸ Real.sq_sqrt (by positivity)
  have hK0 : 0 < K := hK ▸ Real.sqrt_pos.2 (by positivity)
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hu : (gaussianReal 0 1).real (Iic ((gaussianReal 0 1).quantile (1 - 1 / (2 * n)))) =
      1 - 1 / (2 * n) := by
    rw [← cdf_eq_real, Measure.cdf_quantile_of_noAtoms]
    · rw [sub_pos, div_lt_one (by positivity)]
      linarith
    · linarith [show 0 < 1 / (2 * n) by positivity]
  refine ⟨_, hu, ?_⟩
  set u := (gaussianReal 0 1).quantile (1 - 1 / (2 * n))
  have htail : 1 / (4 * n) ≤ (gaussianReal 0 1).real (Icc u K) := by
    have h1 : (gaussianReal 0 1).real (Ici K) ≤ 1 / (4 * n) := by
      refine (measureReal_Ici_gaussianReal_le 1 hK0.le).trans_eq ?_
      have hK3 : -K ^ 2 / (2 * (1 : ℝ≥0)) = -Real.log (4 * n) := by simp [neg_div, hK2]
      rw [hK3, Real.exp_neg, Real.exp_log (by positivity), one_div]
    have h2 : (gaussianReal 0 1).real (Ioi u) = 1 / (2 * n) := by
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, hu]
      ring
    have h3 : (gaussianReal 0 1).real (Ioi u) ≤
        (gaussianReal 0 1).real (Icc u K) + (gaussianReal 0 1).real (Ici K) :=
      (measureReal_mono fun _ hx ↦ (le_total _ K).imp (fun h ↦ ⟨(mem_Ioi.1 hx).le, h⟩) id).trans
        (measureReal_union_le _ _)
    have h4 : 1 / (2 * n) = 1 / (4 * n) + 1 / (4 * n) := by field_simp; norm_num
    linarith
  refine le_trans ?_ (exp_mul_measureReal_Icc_le_measureReal_gaussianReal_Ici
    (inv_nonneg.2 hK0.le) u K)
  have h1 : K⁻¹ ^ 2 ≤ 1 := by
    rw [inv_pow]
    exact inv_le_one_of_one_le₀ (by linarith)
  calc 11 / (200 * n)
    _ = 22 / 100 * (1 / (4 * n)) := by field_simp; norm_num
    _ ≤ _ := mul_le_mul (exp_neg_three_halves_ge.trans (Real.exp_le_exp.2 (by
      rw [mul_inv_cancel₀ hK0.ne']
      linarith))) htail (by positivity) (Real.exp_pos _).le

/-- **The variance of the maximum of Gaussian variables from below** (van Handel, Example 8.20): the
maximum of `n` independent standard Gaussian variables has variance at least
`1 / (100 log (4 n))`. -/
theorem inv_log_le_variance_iSup_stdGaussian (ι : Type*) [Fintype ι] [Nonempty ι] :
    (100 * Real.log (4 * Fintype.card ι))⁻¹ ≤
      Var[fun x ↦ ⨆ i, x i; stdGaussian (EuclideanSpace ℝ ι)] := by
  rw [← map_pi_eq_stdGaussian, variance_map (by fun_prop) (by fun_prop)]
  have hn : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hn0 : (0 : ℝ) < Fintype.card ι := one_pos.trans_le hn
  have hlog : 0 < Real.log (4 * Fintype.card ι) := Real.log_pos (by linarith)
  obtain ⟨u, hu, hq⟩ := exists_gaussianReal_tail_bounds hn rfl
  set K := √(2 * Real.log (4 * Fintype.card ι))
  have hK0 : 0 < K := Real.sqrt_pos.2 (by positivity)
  have hp : 1 / 2 ≤ (gaussianReal 0 1).real (Iic u) ^ Fintype.card ι := by
    have h := one_add_mul_le_pow (a := -(1 / (2 * (Fintype.card ι : ℝ)))) (by
      rw [neg_le_neg_iff, div_le_iff₀ (by positivity)]
      linarith) (Fintype.card ι)
    rw [hu, sub_eq_add_neg]
    refine le_trans (le_of_eq ?_) h
    field_simp
    norm_num
  have hb : (gaussianReal 0 1).real (Iio (u + K⁻¹)) ^ Fintype.card ι ≤ 200 / 211 := by
    have h1 : (gaussianReal 0 1).real (Iio (u + K⁻¹)) ≤
        Real.exp (-(11 / (200 * Fintype.card ι))) := by
      rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]
      linarith [Real.add_one_le_exp (-(11 / (200 * (Fintype.card ι : ℝ))))]
    refine (pow_le_pow_left₀ measureReal_nonneg h1 _).trans ?_
    rw [← Real.exp_natCast_mul, show
      (Fintype.card ι : ℝ) * -(11 / (200 * Fintype.card ι)) = -(11 / 200) by field_simp,
      Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (11 / 200 : ℝ)]
  refine le_trans ?_ (pow_mul_one_sub_pow_mul_sq_le_variance_iSup_pi
    (memLp_id_gaussianReal 2) (le_add_of_nonneg_right (inv_nonneg.2 hK0.le) : u ≤ u + K⁻¹))
  rw [add_sub_cancel_left, inv_pow, Real.sq_sqrt (by positivity)]
  calc (100 * Real.log (4 * Fintype.card ι))⁻¹
    _ ≤ 1 / 2 * (1 - 200 / 211) * (2 * Real.log (4 * Fintype.card ι))⁻¹ := by
      rw [mul_inv, mul_inv, ← mul_assoc]
      gcongr
      norm_num
    _ ≤ _ := by gcongr

end ProbabilityTheory
