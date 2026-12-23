/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ConvexCombination
public import LeanMachineLearning.ForMathlib.Probability.CDFSeparation
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionStrictConvexity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathWeights

/-!
# The value of the recursion is strictly convex in the law of a monotone path

Let `V(q)` be the value of the recursion with the terminal function `f` at a monotone path
`q : (0, 1) → [0, T]`. It is a function of the law of `q`. This file proves that `V` is strictly
convex in this law, if `f` has bounded first and second derivatives and
`f''(x) ≥ κ / cosh (k x)` with `κ > 0`.

The recursion with `N` levels of the variance `T / N`, whose weights are the values of the
distribution function of the law, converges to `V(q)`. For finitely many levels the convexity has a
gain that does not depend on `N` (`SpinGlasses.parisiRecursion_combination_add_sq_le`). The gain is
positive because two different distribution functions differ by a positive number on an interval
(`ProbabilityTheory.exists_forall_mem_Ico_le_cdf_sub`).

## Main results

* `SpinGlasses.monotonePathRecursion_lt_of_map_eq`: the strict convexity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped NNReal

namespace SpinGlasses

variable {f : ℝ → ℝ} {D D₂ T κ k a b : ℝ}

/-- For a small step `u` the grid of the points `p u` has five points in `[t, t + s)` with distances
of at least `s / 10`. -/
private theorem exists_five_grid_points {t s u : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (hu : 0 < u)
    (hus : u ≤ s / 10) : ∃ i₀ i₁ i₂ i₃ i₄ : ℕ, i₀ ≤ i₁ ∧ i₁ ≤ i₂ ∧ i₂ ≤ i₃ ∧ i₃ ≤ i₄ ∧
      i₄ * u < t + s ∧ t ≤ i₀ * u ∧ s / 10 ≤ i₁ * u - i₀ * u ∧ s / 10 ≤ i₂ * u - i₁ * u ∧
        s / 10 ≤ i₃ * u - i₂ * u ∧ s / 10 ≤ i₄ * u - i₃ * u := by
  have h (j : ℕ) : t + j * (s / 5) ≤ ⌈(t + j * (s / 5)) / u⌉₊ * u ∧
      ⌈(t + j * (s / 5)) / u⌉₊ * u < t + j * (s / 5) + s / 10 := by
    refine ⟨(div_le_iff₀ hu).1 (Nat.le_ceil _), ?_⟩
    have h1 := Nat.ceil_lt_add_one (a := (t + j * (s / 5)) / u) (by positivity)
    have h2 := mul_lt_mul_of_pos_right h1 hu
    rw [add_mul, div_mul_cancel₀ _ hu.ne', one_mul] at h2
    linarith
  have hmono (j : ℕ) : ⌈(t + j * (s / 5)) / u⌉₊ ≤ ⌈(t + (j + 1 : ℕ) * (s / 5)) / u⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (by push_cast; linarith) hu.le)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  refine ⟨_, _, _, _, _, hmono 0, hmono 1, hmono 2, hmono 3, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    push_cast at h0 h1 h2 h3 h4 ⊢ <;> linarith

/-- The sum of the error terms of the `N` levels has the order `1 / N`, if the weights are at least
`e`. -/
private theorem sum_error_le (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hT : 0 ≤ T) (A : ℝ)
    {N : ℕ} (hN : N ≠ 0) {e : ℝ} (he : 0 < e) {ζ ζ' : ℕ → ℝ} (hζ : ∀ p < N, e ≤ ζ p)
    (hζ' : ∀ p < N, e ≤ ζ' p) : ∑ p ∈ Finset.range N, (a / (2 * ζ p) + b / (2 * ζ' p)) *
      (√(T / N) ^ 4 * A ^ 2) ≤ T ^ 2 * A ^ 2 / (2 * e) / N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  refine (Finset.sum_le_card_nsmul _ _ (1 / (2 * e) * ((T / N) ^ 2 * A ^ 2))
    fun p hp => ?_).trans_eq ?_
  · rw [show √(T / N) ^ 4 = (√(T / N) ^ 2) ^ 2 by ring, Real.sq_sqrt (div_nonneg hT hN0.le)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← hab, add_div]
    have h1 := hζ p (Finset.mem_range.1 hp)
    have h2 := hζ' p (Finset.mem_range.1 hp)
    gcongr
  · rw [Finset.card_range, nsmul_eq_mul]
    field_simp

/-- The gain in the convexity for `N` levels of the same variance does not depend on `N`. The
weights are at least `e > 0`, and `ζ - ζ' ≥ d` at the levels in the interval `[t, t + s)`. -/
private theorem exists_pos_forall_parisiRecursion_add_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hκ : 0 < κ)
    (h : ∀ x, κ * (Real.cosh (k * x))⁻¹ ≤ deriv (deriv f) x) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) {t s d : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (hd : 0 < d) (hT : t + s ≤ T) :
    ∃ G > 0, ∀ (N : ℕ), N ≠ 0 → T / N ≤ s / 10 → ∀ (e : ℝ), 0 < e → ∀ ζ ζ' : ℕ → ℝ,
      (∀ p < N, ζ p ∈ Icc e 1) → (∀ p < N, ζ' p ∈ Icc e 1) →
      (∀ p : ℕ, (p : ℝ) * (T / N) ∈ Ico t (t + s) → d ≤ ζ p - ζ' p) →
      parisiRecursion f N (fun p => a * ζ p + b * ζ' p) (fun _ => √(T / N)) 0 + G -
          T ^ 2 * (D₂ + D ^ 2) ^ 2 / (2 * e) / N ≤
        a * parisiRecursion f N ζ (fun _ => √(T / N)) 0 +
          b * parisiRecursion f N ζ' (fun _ => √(T / N)) 0 := by
  have hT0 : 0 < T := by linarith
  have hpos (x : ℝ) : 0 ≤ deriv (deriv f) x :=
    (mul_nonneg hκ.le (inv_nonneg.2 (Real.cosh_pos _).le)).trans (h x)
  have hc : ConvexOn ℝ univ f := convexOn_univ_of_deriv2_nonneg hf hf' hpos
  set C := D ^ 2 * (Real.exp (|k| * (D * T)) / (2 * κ)) *
    Real.exp ((k ^ 2 / 2 + |k| * D) * T) + 1 with hC
  have hC0 : 0 < C := by positivity
  set η := (κ * Real.exp (-((k ^ 2 / 2 + |k| * D) * T))) ^ 2 with hη
  refine ⟨(a * b * (d * η * (s / 10) ^ 2 / 2)) ^ 2 / C, by positivity,
    fun N hN hNs e he ζ ζ' hζ hζ' hdiff => ?_⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hu : 0 < T / N := div_pos hT0 hN0
  have hsq := Real.sq_sqrt hu.le
  have hsum : ∑ _ ∈ Finset.range N, √(T / N) ^ 2 = T := by
    rw [hsq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hN0.ne']
  have hsumI (m n : ℕ) (hmn : m ≤ n) : ∑ _ ∈ Finset.Ico m n, √(T / N) ^ 2 =
      n * (T / N) - m * (T / N) := by
    rw [hsq, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hmn, sub_mul]
  have hpos' {ξ : ℕ → ℝ} (hξ : ∀ p < N, ξ p ∈ Icc e 1) (p : ℕ) (hp : p < N) : ξ p ∈ Ioc 0 1 :=
    ⟨he.trans_le (hξ p hp).1, (hξ p hp).2⟩
  obtain ⟨i₀, i₁, i₂, i₃, i₄, h01, h12, h23, h34, h4, h0, g1, g2, g3, g4⟩ :=
    exists_five_grid_points ht hs hu hNs
  have h4N : i₄ ≤ N := by
    have h5 : (i₄ : ℝ) * (T / N) ≤ N * (T / N) := by
      rw [mul_div_cancel₀ _ hN0.ne']
      linarith
    exact_mod_cast le_of_mul_le_mul_right h5 hu
  obtain ⟨i, hi, hJ⟩ := exists_mul_le_abs_weighted_second_moments (r := N) (d := d) (η := η)
    (l := s / 10) (g := fun p => (ζ p - ζ' p) * √(T / N) ^ 2) (v := fun _ => √(T / N) ^ 2)
    (Φ := fun p => parisiDerivSecondMoment f N (fun p => a * ζ p + b * ζ' p) (fun _ => √(T / N))
      p 0) hd.le (sq_nonneg _) (by positivity) (fun _ => sq_nonneg _) (fun p hp => by
      have h1 := mul_sq_le_parisiDerivSecondMoment_succ_sub hf hD hf' hD₂ hκ.le h
        (fun _ => √(T / N)) hp (fun q hq => (convex_Icc (0 : ℝ) 1)
          (Ioc_subset_Icc_self (hpos' hζ q hq)) (Ioc_subset_Icc_self (hpos' hζ' q hq)) ha.le hb.le
            hab) 0
      rw [hsum, mul_zero, Real.cosh_zero, inv_one, mul_one] at h1
      rwa [hη, mul_comm]) h01 h12 h23 h34 h4N (fun p hp => mul_le_mul_of_nonneg_right (hdiff p
        ⟨h0.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.mem_Ico.1 hp).1) hu.le),
          (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.mem_Ico.1 hp).2.le) hu.le).trans_lt
            h4⟩) (sq_nonneg _)) (by rwa [hsumI _ _ h01]) (by rwa [hsumI _ _ h12])
              (by rwa [hsumI _ _ h23]) (by rwa [hsumI _ _ h34])
  have hgain := parisiRecursion_combination_add_sq_le hf hD hf' hD₂
    (abs_deriv_deriv_parisiRecursion_le_of_convexOn hf hD hf' hD₂ hc) hκ h ha.le hb.le hab hi
    (fun _ => √(T / N)) (hpos' hζ) (hpos' hζ') 0 hC0 (by
      rw [hsum, mul_zero, Real.cosh_zero, mul_one]
      exact (le_add_of_nonneg_right zero_le_one))
  have := div_le_div_of_nonneg_right ((pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    hJ (mul_pos ha hb).le) 2).trans_eq (by rw [mul_pow, sq_abs, ← mul_pow])) hC0.le
  linarith [sum_error_le ha hb hab hT0.le (D₂ + D ^ 2) hN he (fun p hp => (hζ p hp).1)
    fun p hp => (hζ' p hp).1]

/-- The law of the path `q` at a uniform point of `(0, 1)`. -/
local notation "𝓛[" q "]" => Measure.map q (volume.restrict (Ioo (0 : ℝ) 1))

/-- A value of the distribution function of a path, moved away from `0` by `e`. -/
private theorem IsMonotonePath.mix_mem_Icc {p : ℝ → ℝ} (hp : IsMonotonePath T p) {e : ℝ}
    (he1 : e ≤ 1) (x : ℝ) : (1 - e) * 𝓛[p].real (Iic x) + e ∈ Icc e 1 := by
  have := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  have h2 : 0 ≤ 1 - e := by linarith
  exact ⟨le_add_of_nonneg_left (mul_nonneg h2 measureReal_nonneg),
    by linarith [mul_le_of_le_one_right h2 (measureReal_le_one (μ := 𝓛[p]) (s := Iic x))]⟩

/-- If the weights move away from `0` by `e`, the value of the recursion changes by `O(e)`. -/
private theorem IsMonotonePath.abs_parisiRecursion_mix_sub_le {p : ℝ → ℝ} (hp : IsMonotonePath T p)
    {K : ℝ≥0} (hf : LipschitzWith K f) {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (N : ℕ) :
    |parisiRecursion f N (fun j => (1 - e) * 𝓛[p].real (Iic (j * (T / N))) + e)
        (fun _ => √(T / N)) 0 -
      parisiRecursion f N (fun j => 𝓛[p].real (Iic (j * (T / N)))) (fun _ => √(T / N)) 0| ≤
    K ^ 2 * T * e / 2 := by
  have := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  have hT0 := hp.nonneg_total
  refine (abs_parisiRecursion_sub_weight_le hf _ (fun j _ => he.trans (hp.mix_mem_Icc he1 _).1)
    (fun j _ => measureReal_nonneg) 0).trans ?_
  rw [Real.sq_sqrt (div_nonneg hT0 N.cast_nonneg)]
  have hsum := Finset.sum_le_card_nsmul (Finset.range N) (fun j => T / N *
    |(1 - e) * 𝓛[p].real (Iic (j * (T / N))) + e - 𝓛[p].real (Iic (j * (T / N)))|) (T / N * e)
    fun j _ => by
      have h1 : 0 ≤ 𝓛[p].real (Iic (j * (T / N))) := measureReal_nonneg
      have h2 : 𝓛[p].real (Iic (j * (T / N))) ≤ 1 := measureReal_le_one
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (div_nonneg hT0 N.cast_nonneg) <;>
        linarith [mul_nonneg he h1, mul_le_of_le_one_right he h2]
  rw [Finset.card_range, nsmul_eq_mul, ← mul_assoc] at hsum
  have hNT : (N : ℝ) * (T / N) ≤ T := by
    rcases eq_or_ne (N : ℝ) 0 with h | h
    · simpa [h] using hT0
    · rw [mul_div_cancel₀ _ h]
  have h3 := mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right hNT he))
    (by positivity : 0 ≤ (K : ℝ) ^ 2 / 2)
  linarith

/-- The strict convexity if the distribution function of the law of `p` is larger than the one of
the law of `p'` on an interval. -/
private theorem monotonePathRecursion_lt_of_forall_mem_Ico (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hκ : 0 < κ)
    (h : ∀ x, κ * (Real.cosh (k * x))⁻¹ ≤ deriv (deriv f) x) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) {q p p' : ℝ → ℝ} (hq : IsMonotonePath T q) (hp : IsMonotonePath T p)
    (hp' : IsMonotonePath T p')
    (hlaw : ∀ x, 𝓛[q].real (Iic x) = a * 𝓛[p].real (Iic x) + b * 𝓛[p'].real (Iic x))
    {t s d : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (hd : 0 < d) (hT : t + s ≤ T)
    (hle : ∀ x ∈ Ico t (t + s), d ≤ 𝓛[p].real (Iic x) - 𝓛[p'].real (Iic x)) :
    monotonePathRecursion f T q < a * monotonePathRecursion f T p +
      b * monotonePathRecursion f T p' := by
  have hT0 : 0 ≤ T := hq.nonneg_total
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  obtain ⟨G, hG, hgain⟩ := exists_pos_forall_parisiRecursion_add_le hf hD hf' hD₂ hκ h ha hb hab ht
    hs (half_pos hd) hT
  obtain ⟨e, he0, he1, heG⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 2 ∧ D ^ 2 * T * e ≤ G / 2 := by
    refine ⟨min (1 / 2) (G / (2 * (D ^ 2 * T + 1))), by positivity, min_le_left _ _, ?_⟩
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    linarith
  -- the weights are the values of the distribution functions, moved away from `0`
  have hmix {p : ℝ → ℝ} (hp : IsMonotonePath T p) (x : ℝ) := hp.mix_mem_Icc (by linarith : e ≤ 1) x
  have hclose {p : ℝ → ℝ} (hp : IsMonotonePath T p) (N : ℕ) :=
    hp.abs_parisiRecursion_mix_sub_le hL he0.le (by linarith : e ≤ 1) N
  simp only [Real.coe_toNNReal _ hD0] at hclose
  have hev : ∀ᶠ N : ℕ in atTop, parisiRecursion f N (fun j => 𝓛[q].real (Iic (j * (T / N))))
      (fun _ => √(T / N)) 0 + G / 2 - T ^ 2 * (D₂ + D ^ 2) ^ 2 / (2 * e) / N ≤
        a * parisiRecursion f N (fun j => 𝓛[p].real (Iic (j * (T / N)))) (fun _ => √(T / N)) 0 +
          b * parisiRecursion f N (fun j => 𝓛[p'].real (Iic (j * (T / N))))
            (fun _ => √(T / N)) 0 := by
    filter_upwards [eventually_ne_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat
      T).eventually_le_const (show 0 < s / 10 by positivity)] with N hN hNs
    have h1 := hgain N hN hNs e he0 _ _ (fun j _ => hmix hp (j * (T / N)))
      (fun j _ => hmix hp' (j * (T / N))) fun j hj => by
        have h2 := hle _ hj
        have h3 := mul_le_mul_of_nonneg_right he1 (hd.le.trans h2)
        linarith
    rw [show (fun j : ℕ => a * ((1 - e) * 𝓛[p].real (Iic (j * (T / N))) + e) +
      b * ((1 - e) * 𝓛[p'].real (Iic (j * (T / N))) + e)) = fun j : ℕ =>
        (1 - e) * 𝓛[q].real (Iic (j * (T / N))) + e from funext fun j => by
          rw [hlaw]; linear_combination e * hab] at h1
    have c0 := (abs_le.1 (hclose hq N)).1
    have c1 := mul_le_mul_of_nonneg_left (abs_le.1 (hclose hp N)).2 ha.le
    have c2 := mul_le_mul_of_nonneg_left (abs_le.1 (hclose hp' N)).2 hb.le
    have c3 : a * (D ^ 2 * T * e / 2) + b * (D ^ 2 * T * e / 2) = D ^ 2 * T * e / 2 := by
      linear_combination D ^ 2 * T * e / 2 * hab
    linarith
  have hlim := le_of_tendsto_of_tendsto (((hq.tendsto_parisiRecursion_measureReal_Iic hL).add_const
    (G / 2)).sub (tendsto_const_div_atTop_nhds_zero_nat (T ^ 2 * (D₂ + D ^ 2) ^ 2 / (2 * e))))
    (((hp.tendsto_parisiRecursion_measureReal_Iic hL).const_mul a).add
      ((hp'.tendsto_parisiRecursion_measureReal_Iic hL).const_mul b)) hev
  linarith

/-- **The value of the recursion is strictly convex in the law of the path.** Let the terminal
function `f` have bounded first and second derivatives, and let `f''(x) ≥ κ / cosh (k x)` with
`κ > 0`. If the law of the path `q` is the convex combination of the laws of `p` and `p'` with
positive coefficients `a` and `b`, and if these two laws are different, then
`V(q) < a V(p) + b V(p')`. -/
theorem monotonePathRecursion_lt_of_map_eq (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hκ : 0 < κ)
    (h : ∀ x, κ * (Real.cosh (k * x))⁻¹ ≤ deriv (deriv f) x) (ha : 0 < a) (hb : 0 < b)
    {q p p' : ℝ → ℝ} (hq : IsMonotonePath T q) (hp : IsMonotonePath T p)
    (hp' : IsMonotonePath T p')
    (hlaw : 𝓛[q] = ENNReal.ofReal a • 𝓛[p] + ENNReal.ofReal b • 𝓛[p']) (hne : 𝓛[p] ≠ 𝓛[p']) :
    monotonePathRecursion f T q < a * monotonePathRecursion f T p +
      b * monotonePathRecursion f T p' := by
  have hprob {p : ℝ → ℝ} (hp : IsMonotonePath T p) : IsProbabilityMeasure 𝓛[p] :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  have := hprob hq
  have := hprob hp
  have := hprob hp'
  have hsupp {p : ℝ → ℝ} (hp : IsMonotonePath T p) : ∀ᵐ x ∂𝓛[p], x ∈ Icc 0 T :=
    (ae_map_iff hp.aemeasurable measurableSet_Icc).2
      ((ae_restrict_mem measurableSet_Ioo).mono hp.mem_Icc)
  have hreal (S : Set ℝ) : 𝓛[q].real S = a * 𝓛[p].real S + b * 𝓛[p'].real S := by
    have h := measureReal_eq_sum_of_eq_sum_smul (μ := 𝓛[q]) (s := .univ) (c := ![a, b])
      (ν := ![𝓛[p], 𝓛[p']]) (S := S) (by simp [Fin.forall_fin_two, ha.le, hb.le])
      (by rw [Fin.sum_univ_two]; exact hlaw) (by simp [Fin.forall_fin_two])
    rw [Fin.sum_univ_two] at h
    exact h
  have hab : a + b = 1 := by simpa using (hreal univ).symm
  have hsub {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (hμ : ∀ᵐ x ∂μ, x ∈ Icc 0 T) (hν : ∀ᵐ x ∂ν, x ∈ Icc 0 T) {t u d : ℝ} (htu : t < u)
      (hd : 0 < d) (hle : ∀ x ∈ Ico t u, d ≤ cdf μ x - cdf ν x) : 0 ≤ t ∧ u ≤ T := by
    have h1 (x : ℝ) (hx : x ∈ Ico t u) : x ∈ Ico 0 T :=
      mem_Ico_of_cdf_lt_cdf hμ hν (sub_pos.1 (hd.trans_le (hle x hx)))
    exact ⟨(h1 t ⟨le_rfl, htu⟩).1, le_of_forall_lt fun c hc => (le_max_left c t).trans_lt
      (h1 _ ⟨le_max_right _ _, max_lt hc htu⟩).2⟩
  obtain ⟨t, u, d, htu, hd, hle | hle⟩ := exists_forall_mem_Ico_le_cdf_sub hne
  · obtain ⟨h0, hT⟩ := hsub (hsupp hp) (hsupp hp') htu hd hle
    exact monotonePathRecursion_lt_of_forall_mem_Ico hf hD hf' hD₂ hκ h ha hb hab hq hp hp'
      (fun x => hreal _) h0 (sub_pos.2 htu) hd (by linarith) (by
        simpa only [add_sub_cancel, cdf_eq_real] using hle)
  · obtain ⟨h0, hT⟩ := hsub (hsupp hp') (hsupp hp) htu hd hle
    rw [add_comm]
    exact monotonePathRecursion_lt_of_forall_mem_Ico hf hD hf' hD₂ hκ h hb ha
      ((add_comm _ _).trans hab) hq hp' hp (fun x => (hreal _).trans (add_comm _ _)) h0
      (sub_pos.2 htu) hd (by linarith) (by simpa only [add_sub_cancel, cdf_eq_real] using hle)

end SpinGlasses
