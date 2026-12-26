/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Hardy–Littlewood–Karamata Tauberian theorem

If `a ≥ 0` and `(1 - w) ^ ρ ∑ aₖ wᵏ → A` as `w → 1⁻`, then `∑_{k < n} aₖ ~ A n ^ ρ / Γ (ρ + 1)`.
If `a` is moreover antitone, then `aₙ ~ A n ^ (ρ - 1) / Γ ρ`.

## Main results

* `Real.tendsto_sum_range_div_rpow_of_tendsto_one_sub_rpow_mul_tsum`: the Tauberian theorem.
* `Real.tendsto_rpow_mul_of_antitone`: from partial sums to antitone terms.

## References

* J. Karamata, *Über die Hardy–Littlewoodschen Umkehrungen des Abelschen Stetigkeitssatzes*,
  Math. Z. 32 (1930), 319–320.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology Polynomial

namespace Real

/-- The tested series `n ^ (-ρ) ∑ₖ aₖ wᵏ f (wᵏ)` with `w = exp (-1 / n)`. -/
local notation "T[" a ", " ρ ", " n ", " f "]" =>
  (∑' k : ℕ, a k * exp (-((k : ℝ) / n)) * f (exp (-((k : ℝ) / n)))) / (n : ℝ) ^ (ρ : ℝ)

/-- The limiting functional `A / Γ ρ ∫ t ^ (ρ - 1) exp (-t) f (exp (-t))`. -/
local notation "L[" A ", " ρ ", " f "]" =>
  (A : ℝ) / Gamma ρ * ∫ t in Set.Ioi (0 : ℝ), t ^ ((ρ : ℝ) - 1) * exp (-t) * f (exp (-t))

private lemma exp_neg_div_mem (k n : ℕ) : exp (-((k : ℝ) / n)) ∈ Icc (0 : ℝ) 1 :=
  ⟨(exp_pos _).le, exp_le_one_iff.2 (neg_nonpos.2 (by positivity))⟩

variable {a : ℕ → ℝ} {ρ A : ℝ}

/-- The tested series of a bounded function converges absolutely. -/
private lemma summable_tested (ha : ∀ k, 0 ≤ a k)
    (hs : ∀ w ∈ Ico (0 : ℝ) 1, Summable fun k ↦ a k * w ^ k) {n : ℕ} (hn : 0 < n)
    {f : ℝ → ℝ} {C : ℝ} (hf : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ C) :
    Summable fun k : ℕ ↦ a k * exp (-((k : ℝ) / n)) * f (exp (-((k : ℝ) / n))) := by
  have hw : exp (-(1 / (n : ℝ))) ∈ Ico (0 : ℝ) 1 :=
    ⟨(exp_pos _).le, exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))⟩
  refine .of_norm_bounded ((hs _ hw).mul_right C) fun k ↦ ?_
  have hpow : exp (-(1 / (n : ℝ))) ^ k = exp (-((k : ℝ) / n)) := by
    rw [← exp_natCast_mul]
    ring_nf
  rw [norm_mul, hpow, norm_of_nonneg (mul_nonneg (ha k) (exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (hf _ (exp_neg_div_mem k n)) (mul_nonneg (ha k) (exp_pos _).le)

/-- The limiting functional is defined on bounded functions, measurable after `exp (-·)`. -/
private lemma integrableOn_tested (hρ : 0 < ρ) {f : ℝ → ℝ} {C : ℝ}
    (hm : AEStronglyMeasurable (fun t ↦ f (exp (-t))) (volume.restrict (Ioi 0)))
    (hf : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ C) :
    IntegrableOn (fun t ↦ t ^ (ρ - 1) * exp (-t) * f (exp (-t))) (Ioi 0) := by
  have h : IntegrableOn (fun t ↦ exp (-t) * t ^ (ρ - 1)) (Ioi 0) := GammaIntegral_convergent hρ
  simp_rw [mul_comm (exp _)] at h
  refine h.mul_bdd (c := C) hm ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
  exact hf _ ⟨(exp_pos _).le, exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt ht))⟩

/-- `n (1 - exp (-c / n)) → c`. -/
private lemma tendsto_mul_one_sub_exp (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - exp (-(c / n)))) atTop (𝓝 c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - exp (-(c * x))) c 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul c).neg.exp).const_sub 1
    simpa using h
  have hx : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atTop_nhds_zero_nat
      ((eventually_gt_atTop 0).mono fun n hn ↦ inv_ne_zero (Nat.cast_ne_zero.2 hn.ne'))
  refine ((hasDerivAt_iff_tendsto_slope.1 hd).comp hx).congr fun n ↦ ?_
  simp [slope_def_field, div_eq_inv_mul, mul_comm]

/-- The Tauberian hypothesis on monomials. -/
private lemma tendsto_tested_pow (hρ : 0 < ρ)
    (h : Tendsto (fun w ↦ (1 - w) ^ ρ * ∑' k, a k * w ^ k) (𝓝[<] 1) (𝓝 A)) (j : ℕ) :
    Tendsto (fun n : ℕ ↦ T[a, ρ, n, fun y ↦ y ^ j]) atTop (𝓝 L[A, ρ, fun y ↦ y ^ j]) := by
  set c : ℝ := j + 1 with hc
  have hc0 : 0 < c := by positivity
  have hL : L[A, ρ, fun y ↦ y ^ j] = A * (c ^ ρ)⁻¹ := by
    have h1 : ∫ t in Ioi (0 : ℝ), t ^ (ρ - 1) * exp (-t) * exp (-t) ^ j =
        (1 / c) ^ ρ * Gamma ρ := by
      rw [← integral_rpow_mul_exp_neg_mul_Ioi hρ hc0]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp only [mul_assoc, ← exp_natCast_mul, ← exp_add, hc]
      ring_nf
    rw [h1, one_div, inv_rpow hc0.le]
    field_simp [(Gamma_pos_of_pos hρ).ne']
  have hw : Tendsto (fun n : ℕ ↦ exp (-(c / n))) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      ((eventually_gt_atTop 0).mono fun n hn ↦
        exp_lt_one_iff.2 (neg_lt_zero.2 (div_pos hc0 (Nat.cast_pos.2 hn))))
    simpa using (tendsto_const_div_atTop_nhds_zero_nat c).neg.rexp
  have h2 := (h.comp hw).mul
    (((tendsto_mul_one_sub_exp c).rpow_const (.inl hc0.ne')).inv₀ (rpow_pos_of_pos hc0 ρ).ne')
  rw [hL]
  refine h2.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : 0 < 1 - exp (-(c / n)) := sub_pos.2 (exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity)))
  have hsum : ∑' k : ℕ, a k * exp (-((k : ℝ) / n)) * exp (-((k : ℝ) / n)) ^ j =
      ∑' k : ℕ, a k * exp (-(c / n)) ^ k := tsum_congr fun k ↦ by
    rw [mul_assoc, ← pow_succ', ← exp_natCast_mul, ← exp_natCast_mul, hc]
    push_cast
    ring_nf
  simp only [Function.comp_apply]
  rw [hsum, mul_rpow hn0.le h1.le]
  field_simp [(rpow_pos_of_pos h1 ρ).ne', (rpow_pos_of_pos hn0 ρ).ne']

/-- The Tauberian hypothesis on polynomials. -/
private lemma tendsto_tested_polynomial (ha : ∀ k, 0 ≤ a k) (hρ : 0 < ρ)
    (hs : ∀ w ∈ Ico (0 : ℝ) 1, Summable fun k ↦ a k * w ^ k)
    (h : Tendsto (fun w ↦ (1 - w) ^ ρ * ∑' k, a k * w ^ k) (𝓝[<] 1) (𝓝 A)) (p : ℝ[X]) :
    Tendsto (fun n : ℕ ↦ T[a, ρ, n, fun y ↦ p.eval y]) atTop (𝓝 L[A, ρ, fun y ↦ p.eval y]) := by
  have hb (j : ℕ) : ∀ y ∈ Icc (0 : ℝ) 1, |y ^ j| ≤ 1 := fun y hy ↦ by
    rw [abs_of_nonneg (pow_nonneg hy.1 _)]
    exact pow_le_one₀ hy.1 hy.2
  have hL : L[A, ρ, fun y ↦ p.eval y] =
      ∑ j ∈ range (p.natDegree + 1), p.coeff j * L[A, ρ, fun y ↦ y ^ j] := by
    simp only [Polynomial.eval_eq_sum_range, mul_sum]
    rw [integral_finsetSum _ fun j _ ↦ ?_, mul_sum]
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm, ← integral_const_mul (p.coeff j)]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun t ↦ by ring)
    · refine IntegrableOn.congr_fun ((integrableOn_tested hρ (f := fun y ↦ y ^ j)
        (by fun_prop) (hb j)).const_mul (p.coeff j)) (fun t _ ↦ by ring) measurableSet_Ioi
  rw [hL]
  refine (tendsto_finsetSum _ fun j _ ↦ (tendsto_tested_pow hρ h j).const_mul (p.coeff j)).congr'
    ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  simp only [mul_div_assoc', ← sum_div, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun j _ ↦ (summable_tested ha hs hn (hb j)).mul_left _]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [Polynomial.eval_eq_sum_range, mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

/-- The limiting functional on two uniformly close functions. -/
private lemma abs_limit_sub_le (hρ : 0 < ρ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {C D δ : ℝ} (hC : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ C) (hD : ∀ y ∈ Icc (0 : ℝ) 1, |g y| ≤ D)
    (hδ0 : 0 < δ) (hfg : ∀ y ∈ Icc (0 : ℝ) 1, |g y - f y| < δ) :
    |L[A, ρ, f] - L[A, ρ, g]| ≤
      |A / Gamma ρ| * (∫ t in Ioi (0 : ℝ), t ^ (ρ - 1) * exp (-t)) * δ := by
  have hi1 := integrableOn_tested hρ (f := f) (by fun_prop) hC
  have hi2 := integrableOn_tested hρ (f := g) (by fun_prop) hD
  rw [← mul_sub, abs_mul, mul_assoc, ← integral_sub hi1 hi2, ← integral_mul_const]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (f := fun t ↦
    t ^ (ρ - 1) * exp (-t) * f (exp (-t)) - t ^ (ρ - 1) * exp (-t) * g (exp (-t)))
    ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)) (abs_nonneg _)
  · have h0 := integrableOn_tested hρ (f := fun _ ↦ δ) (C := δ) (by fun_prop)
      fun _ _ ↦ (abs_of_pos hδ0).le
    exact h0
  · have hw : 0 ≤ t ^ (ρ - 1) * exp (-t) := mul_nonneg (rpow_nonneg (le_of_lt ht) _)
      (exp_pos _).le
    rw [← mul_sub, norm_mul, norm_of_nonneg hw, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hfg _ ⟨(exp_pos _).le,
      exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt ht))⟩).le hw

/-- The Tauberian hypothesis on continuous functions, by Weierstrass approximation. -/
private lemma tendsto_tested_continuous (ha : ∀ k, 0 ≤ a k) (hρ : 0 < ρ)
    (hs : ∀ w ∈ Ico (0 : ℝ) 1, Summable fun k ↦ a k * w ^ k)
    (h : Tendsto (fun w ↦ (1 - w) ^ ρ * ∑' k, a k * w ^ k) (𝓝[<] 1) (𝓝 A))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n : ℕ ↦ T[a, ρ, n, f]) atTop (𝓝 L[A, ρ, f]) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have h1 := tendsto_tested_polynomial ha hρ hs h 1
  set M : ℝ := |L[A, ρ, fun y ↦ (1 : ℝ[X]).eval y]| + 1 with hM
  set I : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (ρ - 1) * exp (-t) with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le
  set δ : ℝ := ε / (4 * (M + |A / Gamma ρ| * I + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn δ hδ0
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hf.continuousOn
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    p.continuous.continuousOn
  have hL : |L[A, ρ, f] - L[A, ρ, fun y ↦ p.eval y]| ≤ |A / Gamma ρ| * I * δ :=
    abs_limit_sub_le hρ hf p.continuous hC hD hδ0 hp
  have hev1 : ∀ᶠ n : ℕ in atTop, T[a, ρ, n, fun y ↦ (1 : ℝ[X]).eval y] ≤ M :=
    h1.eventually_le_const ((le_abs_self _).trans_lt (lt_add_one _))
  have hev2 := (tendsto_tested_polynomial ha hρ hs h p).eventually
    (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity))
  refine eventually_atTop.1 ?_
  filter_upwards [hev1, hev2, eventually_gt_atTop 0] with n hn1 hn2 hn
  have hT : |T[a, ρ, n, f] - T[a, ρ, n, fun y ↦ p.eval y]| ≤ δ * M := by
    have s1 := summable_tested ha hs hn hC
    have s2 := summable_tested ha hs hn (f := fun y ↦ p.eval y) hD
    have s3 := summable_tested ha hs hn (f := fun y ↦ (1 : ℝ[X]).eval y) (C := 1) (by simp)
    have hnρ : (0 : ℝ) < (n : ℝ) ^ ρ := rpow_pos_of_pos (Nat.cast_pos.2 hn) ρ
    rw [div_sub_div_same, ← s1.tsum_sub s2, abs_div, abs_of_pos hnρ, div_le_iff₀ hnρ]
    rw [div_le_iff₀ hnρ] at hn1
    refine (norm_tsum_le_tsum_norm (s1.sub s2).norm).trans ?_
    refine ((s1.sub s2).norm.tsum_le_tsum (fun k ↦ ?_) (s3.mul_left δ)).trans ?_
    · rw [← mul_sub, norm_mul, norm_of_nonneg (mul_nonneg (ha k) (exp_pos _).le),
        Real.norm_eq_abs, abs_sub_comm, Polynomial.eval_one, mul_one, mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hp _ (exp_neg_div_mem k n)).le
        (mul_nonneg (ha k) (exp_pos _).le)
    · rw [tsum_mul_left, mul_assoc]
      exact mul_le_mul_of_nonneg_left hn1 hδ0.le
  have hsmall : δ * M + |A / Gamma ρ| * I * δ ≤ ε / 4 := by
    have h4 : δ * (4 * (M + |A / Gamma ρ| * I + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  rw [Real.dist_eq] at hn2
  rw [Real.dist_eq]
  have t1 := abs_sub_le (T[a, ρ, n, f]) (T[a, ρ, n, fun y ↦ p.eval y]) (L[A, ρ, f])
  have t2 := abs_sub_le (T[a, ρ, n, fun y ↦ p.eval y]) (L[A, ρ, fun y ↦ p.eval y]) (L[A, ρ, f])
  rw [abs_sub_comm (L[A, ρ, fun y ↦ p.eval y])] at t2
  linarith

/-- The lower ramps tend to `y⁻¹ 1_{c ≤ y}` away from `c`. -/
private lemma tendsto_ramp_lower {c y : ℝ} {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hd0 : ∀ i, 0 < d i) (hy : y ≠ c) :
    Tendsto (fun i ↦ max 0 (min 1 ((y - c) / d i)) * (max y c)⁻¹) atTop
      (𝓝 (if c ≤ y then y⁻¹ else 0)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases hy.lt_or_gt with h | h
  · refine .of_forall fun i ↦ ?_
    have h0 : (y - c) / d i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (hd0 i).le
    beta_reduce
    rw [ite_eq_right h.not_ge, max_eq_left ((min_le_right _ _).trans h0), zero_mul]
  · filter_upwards [hd.eventually_lt_const (sub_pos.2 h)] with i hi
    have h1 : 1 ≤ (y - c) / d i := (one_le_div (hd0 i)).2 hi.le
    rw [ite_eq_left h.le, max_eq_left h.le, min_eq_left h1, max_eq_right zero_le_one, one_mul]

/-- The upper ramps tend to `y⁻¹ 1_{c ≤ y}` away from `c`. -/
private lemma tendsto_ramp_upper {c y : ℝ} {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hd0 : ∀ i, 0 < d i) (hy : y ≠ c) :
    Tendsto (fun i ↦ max 0 (min 1 ((y - (c - d i)) / d i)) * (max y (c - d i))⁻¹) atTop
      (𝓝 (if c ≤ y then y⁻¹ else 0)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases hy.lt_or_gt with h | h
  · filter_upwards [hd.eventually_lt_const (sub_pos.2 h)] with i hi
    have h0 : (y - (c - d i)) / d i ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (hd0 i).le
    rw [ite_eq_right h.not_ge, max_eq_left ((min_le_right _ _).trans h0), zero_mul]
  · refine .of_forall fun i ↦ ?_
    have h1 : 1 ≤ (y - (c - d i)) / d i := (one_le_div (hd0 i)).2 (by linarith)
    beta_reduce
    rw [ite_eq_left h.le, max_eq_left (by linarith [hd0 i] : c - d i ≤ y), min_eq_left h1,
      max_eq_right zero_le_one, one_mul]

/-- Continuous approximations from below and above of `y ↦ y⁻¹ 1_{c ≤ y}`. -/
private lemma exists_sandwich {c : ℝ} (hc0 : 0 < c) :
    ∃ lo hi : ℕ → ℝ → ℝ, (∀ i, Continuous (lo i)) ∧ (∀ i, Continuous (hi i)) ∧
      (∀ i y, lo i y ≤ if c ≤ y then y⁻¹ else 0) ∧
      (∀ i y, (if c ≤ y then y⁻¹ else 0) ≤ hi i y) ∧
      (∀ i y, |lo i y| ≤ 2 / c) ∧ (∀ i y, |hi i y| ≤ 2 / c) ∧
      (∀ y ≠ c, Tendsto (fun i ↦ lo i y) atTop (𝓝 (if c ≤ y then y⁻¹ else 0))) ∧
      ∀ y ≠ c, Tendsto (fun i ↦ hi i y) atTop (𝓝 (if c ≤ y then y⁻¹ else 0)) := by
  set d : ℕ → ℝ := fun i ↦ c / 2 / (i + 1) with hd
  have hd0 (i : ℕ) : 0 < d i := by positivity
  have hdc (i : ℕ) : d i ≤ c / 2 :=
    div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg i))
  have hdlim : Tendsto d atTop (𝓝 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (c / 2)).comp (tendsto_add_atTop_nat 1)).congr
      fun i ↦ by simp [hd, Function.comp]
  set r : ℝ → ℝ := fun x ↦ max 0 (min 1 x) with hr
  have hr0 (x : ℝ) : 0 ≤ r x := le_max_left _ _
  have hr1 (x : ℝ) : r x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hr_zero {x : ℝ} (hx : x ≤ 0) : r x = 0 := max_eq_left ((min_le_right _ _).trans hx)
  have hr_one {x : ℝ} (hx : 1 ≤ x) : r x = 1 := by simp [hr, min_eq_left hx]
  have hbound {s x y e : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (he : c / 2 ≤ e) :
      |s * (max y e)⁻¹| ≤ 2 / c := by
    have h1 : c / 2 ≤ max y e := he.trans (le_max_right _ _)
    have h2 : 0 < max y e := (half_pos hc0).trans_le h1
    rw [abs_of_nonneg (mul_nonneg hs0 (inv_nonneg.2 h2.le)), show 2 / c = (c / 2)⁻¹ by
      rw [inv_div]]
    exact (mul_le_of_le_one_left (inv_nonneg.2 h2.le) hs1).trans (inv_anti₀ (half_pos hc0) h1)
  have hcont (e : ℝ) (he : 0 < e) (b w : ℝ) : Continuous fun y ↦ r ((y - b) / w) * (max y e)⁻¹ :=
    (by fun_prop : Continuous fun y ↦ max 0 (min 1 ((y - b) / w))).mul
      ((by fun_prop : Continuous fun y ↦ max y e).inv₀ fun y ↦
        (he.trans_le (le_max_right _ _)).ne')
  refine ⟨fun i y ↦ r ((y - c) / d i) * (max y c)⁻¹,
    fun i y ↦ r ((y - (c - d i)) / d i) * (max y (c - d i))⁻¹, fun i ↦ hcont c hc0 c (d i),
    fun i ↦ hcont _ (by linarith [hdc i]) _ _, fun i y ↦ ?_, fun i y ↦ ?_,
    fun i y ↦ hbound (x := 0) (hr0 _) (hr1 _) (by linarith),
    fun i y ↦ hbound (x := 0) (hr0 _) (hr1 _) (by linarith [hdc i]), fun y hy ↦ ?_,
    fun y hy ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · rw [max_eq_left h]
      exact mul_le_of_le_one_left (inv_nonneg.2 (hc0.le.trans h)) (hr1 _)
    · rw [hr_zero (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h]) (hd0 i).le),
        zero_mul]
  · dsimp only
    split_ifs with h
    · rw [max_eq_left (by linarith [hd0 i]), hr_one ((one_le_div (hd0 i)).2 (by linarith)),
        one_mul]
    · exact mul_nonneg (hr0 _) (inv_nonneg.2 ((by linarith [hdc i] : (0 : ℝ) ≤ c - d i).trans
        (le_max_right _ _)))
  · exact tendsto_ramp_lower hdlim hd0 hy
  · exact tendsto_ramp_upper hdlim hd0 hy

/-- The limiting functional on `y ↦ y⁻¹ 1_{e⁻¹ ≤ y}`. -/
private lemma limit_functional_indicator (hρ : 0 < ρ) :
    L[A, ρ, fun y ↦ if exp (-1) ≤ y then y⁻¹ else 0] = A / Gamma (ρ + 1) := by
  have h : ∫ t in Ioi (0 : ℝ), t ^ (ρ - 1) * exp (-t) *
      (if exp (-1) ≤ exp (-t) then (exp (-t))⁻¹ else 0) = ρ⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := (Ioc (0 : ℝ) 1).indicator
      fun t ↦ t ^ (ρ - 1)) fun t ht ↦ ?_]
    · rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self,
        ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (.inl (by linarith)),
        sub_add_cancel, one_rpow, zero_rpow hρ.ne', sub_zero, one_div]
    · have hiff : exp (-1) ≤ exp (-t) ↔ t ∈ Ioc (0 : ℝ) 1 := by
        rw [exp_le_exp, neg_le_neg_iff]
        exact ⟨fun h ↦ ⟨ht, h⟩, fun h ↦ h.2⟩
      simp only [indicator_apply, ← hiff]
      split_ifs
      · rw [mul_assoc, mul_inv_cancel₀ (exp_pos _).ne', mul_one]
      · rw [mul_zero]
  rw [h, Gamma_add_one hρ.ne']
  field_simp [(Gamma_pos_of_pos hρ).ne']

/-- At `n` the tested series of `y⁻¹ 1_{e⁻¹ ≤ y}` is the partial sum up to `n`. -/
private lemma tested_indicator (a : ℕ → ℝ) (ρ : ℝ) {n : ℕ} (hn : 0 < n) :
    T[a, ρ, n, fun y ↦ if exp (-1) ≤ y then y⁻¹ else 0] =
      (∑ k ∈ range (n + 1), a k) / (n : ℝ) ^ ρ := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hiff (k : ℕ) : exp (-1) ≤ exp (-((k : ℝ) / n)) ↔ k ∈ range (n + 1) := by
    rw [exp_le_exp, neg_le_neg_iff, div_le_one hn0, Nat.cast_le, Finset.mem_range,
      Nat.lt_succ_iff]
  congr 1
  rw [tsum_eq_sum (s := range (n + 1)) fun k hk ↦ ?_]
  · refine sum_congr rfl fun k hk ↦ ?_
    simp only [(hiff k).2 hk, ite_true]
    rw [mul_assoc, mul_inv_cancel₀ (exp_pos _).ne', mul_one]
  · simp only [mt (hiff k).1 hk, ite_false, mul_zero]

/-- The partial sums up to `n` inclusive, by sandwiching the indicator of `[e⁻¹, 1]` divided by
`y` between continuous functions. -/
private lemma tendsto_sum_range_succ_div_rpow (ha : ∀ k, 0 ≤ a k) (hρ : 0 < ρ)
    (hs : ∀ w ∈ Ico (0 : ℝ) 1, Summable fun k ↦ a k * w ^ k)
    (h : Tendsto (fun w ↦ (1 - w) ^ ρ * ∑' k, a k * w ^ k) (𝓝[<] 1) (𝓝 A)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ range (n + 1), a k) / (n : ℝ) ^ ρ) atTop
      (𝓝 (A / Gamma (ρ + 1))) := by
  obtain ⟨lo, hi, hlc, hhc, hlg, hgh, hlb, hhb, hll, hhl⟩ := exists_sandwich (exp_pos (-1))
  set g : ℝ → ℝ := fun y ↦ if exp (-1) ≤ y then y⁻¹ else 0 with hg
  have hgb (y : ℝ) : |g y| ≤ 2 / exp (-1) := abs_le.2
    ⟨(neg_le_neg (le_of_eq rfl)).trans ((neg_le_of_abs_le (hlb 0 y)).trans (hlg 0 y)),
      (hgh 0 y).trans (le_of_abs_le (hhb 0 y))⟩
  have hLg : L[A, ρ, g] = A / Gamma (ρ + 1) := limit_functional_indicator hρ
  -- The limiting functional passes to the limit in the approximations.
  have hlim {f : ℕ → ℝ → ℝ} (hfc : ∀ i, Continuous (f i)) (hfb : ∀ i y, |f i y| ≤ 2 / exp (-1))
      (hfl : ∀ y ≠ exp (-1), Tendsto (fun i ↦ f i y) atTop (𝓝 (g y))) :
      Tendsto (fun i ↦ L[A, ρ, f i]) atTop (𝓝 L[A, ρ, g]) := by
    have hG : IntegrableOn (fun t ↦ t ^ (ρ - 1) * exp (-t)) (Ioi 0) := by
      simpa only [mul_comm] using GammaIntegral_convergent hρ
    refine (tendsto_integral_of_dominated_convergence
      (fun t ↦ t ^ (ρ - 1) * exp (-t) * (2 / exp (-1))) (fun i ↦ ?_) (hG.mul_const _)
      (fun i ↦ ?_) ?_).const_mul _
    · exact (integrableOn_tested hρ (by have := hfc i; fun_prop) fun y _ ↦ hfb i y).1
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hw : 0 ≤ t ^ (ρ - 1) * exp (-t) := mul_nonneg (rpow_nonneg (le_of_lt ht) _)
        (exp_pos _).le
      rw [norm_mul, norm_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (hfb i _) hw
    · filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with t ht
      refine (hfl _ fun h ↦ ht ?_).const_mul _
      exact neg_injective (exp_injective h)
  have hTg : ∀ n : ℕ, 0 < n → T[a, ρ, n, g] = (∑ k ∈ range (n + 1), a k) / (n : ℝ) ^ ρ :=
    fun n hn ↦ tested_indicator a ρ hn
  rw [← hLg]
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨i, hib⟩ := ((hlim hlc hlb hll).eventually_const_lt hb).exists
    filter_upwards [(tendsto_tested_continuous ha hρ hs h (hlc i)).eventually_const_lt hib,
      eventually_gt_atTop 0] with n hn h0
    rw [← hTg n h0]
    refine hn.trans_le (div_le_div_of_nonneg_right ((summable_tested ha hs h0 fun y _ ↦
      hlb i y).tsum_le_tsum (fun k ↦ ?_) (summable_tested ha hs h0 fun y _ ↦ hgb y))
      (rpow_nonneg (Nat.cast_nonneg _) _))
    exact mul_le_mul_of_nonneg_left (hlg i _) (mul_nonneg (ha k) (exp_pos _).le)
  · obtain ⟨i, hib⟩ := ((hlim hhc hhb hhl).eventually_lt_const hb).exists
    filter_upwards [(tendsto_tested_continuous ha hρ hs h (hhc i)).eventually_lt_const hib,
      eventually_gt_atTop 0] with n hn h0
    rw [← hTg n h0]
    refine (div_le_div_of_nonneg_right ((summable_tested ha hs h0 fun y _ ↦ hgb y).tsum_le_tsum
      (fun k ↦ ?_) (summable_tested ha hs h0 fun y _ ↦ hhb i y))
      (rpow_nonneg (Nat.cast_nonneg _) _)).trans_lt hn
    exact mul_le_mul_of_nonneg_left (hgh i _) (mul_nonneg (ha k) (exp_pos _).le)

/-- The slope of the partial sums between `n` and `m ~ c n`. -/
private lemma tendsto_slope_sum_range (hρ : 0 < ρ) {B c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, a k) / (n : ℝ) ^ ρ) atTop (𝓝 B)) (hc : 0 < c)
    (hc1 : c ≠ 1) {m : ℕ → ℕ} (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - ρ) *
      ((∑ k ∈ range (m n), a k - ∑ k ∈ range n, a k) / ((m n : ℝ) - n))) atTop
      (𝓝 (B * ((c ^ ρ - 1) / (c - 1)))) := by
  have hmtop : Tendsto m atTop atTop := by
    refine tendsto_natCast_atTop_iff.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos hc hm
      |>.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_))
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')
  have h1 := ((h.comp hmtop).mul (hm.rpow_const (.inr hρ.le))).sub h
  have h2 := h1.div (hm.sub_const 1) (sub_ne_zero.2 hc1)
  rw [show (B * c ^ ρ - B) / (c - 1) = B * ((c ^ ρ - 1) / (c - 1)) by ring] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hmtop.eventually_gt_atTop 0] with n hn hmn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hm0 : (0 : ℝ) < m n := Nat.cast_pos.2 hmn
  have h3 : (n : ℝ) ^ ρ ≠ 0 := (rpow_pos_of_pos hn0 ρ).ne'
  simp only [Pi.div_apply, Function.comp_apply]
  rw [div_rpow hm0.le hn0.le, div_mul_div_cancel₀ (rpow_pos_of_pos hm0 ρ).ne', ← sub_div,
    rpow_sub hn0, rpow_one, div_sub_one hn0.ne']
  field_simp

/-- For antitone `a` the slope of the partial sums after `n` is at most `aₙ`. -/
private lemma slope_sum_range_le (hanti : Antitone a) {m n : ℕ} (h : n < m) :
    (n : ℝ) ^ (1 - ρ) * ((∑ k ∈ range m, a k - ∑ k ∈ range n, a k) / ((m : ℝ) - n)) ≤
      (n : ℝ) ^ (1 - ρ) * a n := by
  refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (Nat.cast_nonneg _) _)
  have hmn : (0 : ℝ) < (m : ℝ) - n := sub_pos.2 (Nat.cast_lt.2 h)
  rw [div_le_iff₀ hmn, ← sum_Ico_eq_sub _ h.le, ← Nat.cast_sub h.le, mul_comm, ← nsmul_eq_mul,
    ← Nat.card_Ico]
  exact sum_le_card_nsmul _ _ _ fun k hk ↦ hanti (mem_Ico.1 hk).1

/-- For antitone `a` the slope of the partial sums before `n` is at least `aₙ`. -/
private lemma le_slope_sum_range (hanti : Antitone a) {m n : ℕ} (h : m < n) :
    (n : ℝ) ^ (1 - ρ) * a n ≤
      (n : ℝ) ^ (1 - ρ) * ((∑ k ∈ range m, a k - ∑ k ∈ range n, a k) / ((m : ℝ) - n)) := by
  refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (Nat.cast_nonneg _) _)
  have hmn : (0 : ℝ) < (n : ℝ) - m := sub_pos.2 (Nat.cast_lt.2 h)
  rw [← neg_div_neg_eq, neg_sub, neg_sub, le_div_iff₀ hmn, ← sum_Ico_eq_sub _ h.le,
    ← Nat.cast_sub h.le, mul_comm, ← nsmul_eq_mul, ← Nat.card_Ico]
  exact card_nsmul_le_sum _ _ _ fun k hk ↦ hanti (mem_Ico.1 hk).2.le

/-- **The Hardy–Littlewood–Karamata Tauberian theorem.** If `a ≥ 0` and
`(1 - w) ^ ρ ∑ₖ aₖ wᵏ → A` as `w → 1⁻`, then `(∑_{k < n} aₖ) / n ^ ρ → A / Γ (ρ + 1)`. -/
theorem tendsto_sum_range_div_rpow_of_tendsto_one_sub_rpow_mul_tsum (ha : ∀ k, 0 ≤ a k)
    (hρ : 0 < ρ) (hs : ∀ w ∈ Ico (0 : ℝ) 1, Summable fun k ↦ a k * w ^ k)
    (h : Tendsto (fun w ↦ (1 - w) ^ ρ * ∑' k, a k * w ^ k) (𝓝[<] 1) (𝓝 A)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, a k) / (n : ℝ) ^ ρ) atTop (𝓝 (A / Gamma (ρ + 1))) := by
  have h1 := tendsto_sum_range_succ_div_rpow ha hρ hs h
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / (n + 1)) ^ ρ) atTop (𝓝 1) := by
    simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).rpow_const (.inr hρ.le)
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  have h3 := h1.mul h2
  rw [mul_one] at h3
  refine h3.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  beta_reduce
  rw [div_rpow hn0.le (by positivity), Nat.cast_add_one]
  field_simp [(rpow_pos_of_pos hn0 ρ).ne']

/-- **The monotone density theorem.** If `a` is antitone and `(∑_{k < n} aₖ) / n ^ ρ → B`, then
`n ^ (1 - ρ) aₙ → ρ B`. -/
theorem tendsto_rpow_mul_of_antitone (hanti : Antitone a) (hρ : 0 < ρ) {B : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, a k) / (n : ℝ) ^ ρ) atTop (𝓝 B)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - ρ) * a n) atTop (𝓝 (ρ * B)) := by
  have hslope : Tendsto (fun t : ℝ ↦ B * (((1 + t) ^ ρ - 1) / t)) (𝓝[≠] 0) (𝓝 (ρ * B)) := by
    have hd : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ ρ) ρ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := ρ) (.inl (by norm_num))
    rw [mul_comm ρ]
    refine ((hasDerivAt_iff_tendsto_slope.1 hd).const_mul B).congr fun t ↦ ?_
    simp [slope_def_field]
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have h0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), b < B * (((1 + t) ^ ρ - 1) / t) ∧ 0 < t :=
      ((hslope.mono_left (nhdsGT_le_nhdsNE 0)).eventually_const_lt hb).and self_mem_nhdsWithin
    obtain ⟨t, htb, ht⟩ := h0.exists
    have hm : Tendsto (fun n : ℕ ↦ (⌊(1 + t) * n⌋₊ : ℝ) / n) atTop (𝓝 (1 + t)) :=
      (tendsto_nat_floor_mul_div_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    have hnm : ∀ᶠ n : ℕ in atTop, n < ⌊(1 + t) * n⌋₊ :=
      (hm.eventually_const_lt (lt_add_of_pos_right 1 ht)).mono fun n hn ↦ by
        rcases n.eq_zero_or_pos with rfl | h0
        · norm_num at hn
        · exact_mod_cast (one_lt_div (Nat.cast_pos.2 h0)).1 hn
    have hlim := tendsto_slope_sum_range hρ h (by positivity : (0 : ℝ) < 1 + t)
      (by linarith : (1 : ℝ) + t ≠ 1) hm
    rw [add_sub_cancel_left] at hlim
    filter_upwards [hlim.eventually_const_lt htb, hnm] with n hn h1
    exact hn.trans_le (slope_sum_range_le hanti h1)
  · have h0 : ∀ᶠ t in 𝓝[<] (0 : ℝ), B * (((1 + t) ^ ρ - 1) / t) < b ∧ -1 < t ∧ t < 0 :=
      ((hslope.mono_left (nhdsLT_le_nhdsNE 0)).eventually_lt_const hb).and
        (show ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Set.Ioo (-1 : ℝ) 0 from
          Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0))
    obtain ⟨t, htb, ht1, ht⟩ := h0.exists
    have ht2 : 0 < 1 + t := by linarith
    have hm : Tendsto (fun n : ℕ ↦ (⌊(1 + t) * n⌋₊ : ℝ) / n) atTop (𝓝 (1 + t)) :=
      (tendsto_nat_floor_mul_div_atTop ht2.le).comp tendsto_natCast_atTop_atTop
    have hnm : ∀ᶠ n : ℕ in atTop, ⌊(1 + t) * n⌋₊ < n :=
      (eventually_gt_atTop 0).mono fun n hn ↦ (Nat.floor_lt (by positivity)).2
        (mul_lt_of_lt_one_left (Nat.cast_pos.2 hn) (by linarith))
    have hlim := tendsto_slope_sum_range hρ h ht2 (by linarith : (1 : ℝ) + t ≠ 1) hm
    rw [add_sub_cancel_left] at hlim
    filter_upwards [hlim.eventually_lt_const htb, hnm] with n hn h1
    exact (le_slope_sum_range hanti h1).trans_lt hn

end Real
