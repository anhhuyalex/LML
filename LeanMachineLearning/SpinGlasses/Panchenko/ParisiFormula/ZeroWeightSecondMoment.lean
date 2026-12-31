/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.EvenDeriv
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.SumProjectionSecondMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentOfWeight
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightComparison
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionBlocks
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature

/-!
# The second moment of the derivative while the weight is zero

Let the weight function `w` vanish on `[0, s)`, and let `G t` be the second moment of the derivative
at the time `t`. Up to the time `s` the recursion is the heat flow, and
`G t = 𝔼 (𝔼 [g (B s) | B t])²` for a Brownian motion `B` and the derivative `g` of the recursion at
the time `s`. Hoeffding's decomposition of `g` for two independent increments shows that `G` is
midpoint convex on `[0, s]`. For an even terminal function `g` is odd and `G 0 = 0`. So
`G t / t` is nondecreasing on `(0, s]`. A bounded odd function that is not `0` is not linear, and
therefore `2 G (s / 2) < G s` if `G s > 0`.

## Main results

* `SpinGlasses.two_mul_parisiDerivSecondMoment_succ_le`: the second moments of the derivative are a
  convex sequence over levels with the weight `0` and equal variances.
* `SpinGlasses.parisiDerivSecondMomentOfWeight_mul_le_of_eq_zero`: `s G t ≤ t G s`.
* `SpinGlasses.two_mul_parisiDerivSecondMomentOfWeight_half_lt`: `2 G (s / 2) < G s`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {f w : ℝ → ℝ} {D D₂ T : ℝ}

/-- The first two levels with the weight `0`: the derivative and its second moments are Gaussian
integrals of the derivative `g` at the level `2`. -/
private theorem parisiDerivSecondMoment_add_two_of_eq_zero (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (r : ℕ) {ζ δ : ℕ → ℝ} {d : ℝ} (h0 : ζ 0 = 0) (h1 : ζ 1 = 0)
    (hd0 : δ 0 = d) (hd1 : δ 1 = d) (x : ℝ) {g : ℝ → ℝ} (hg' : ∀ y, g y =
      deriv (parisiRecursion f r (fun p => ζ (p + 2)) fun p => δ (p + 2)) (x + d * y)) :
    parisiDerivSecondMoment f (r + 2) ζ δ 2 x = ∫ z : ℝ × ℝ, g (z.1 + z.2) ^ 2
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) ∧
      parisiDerivSecondMoment f (r + 2) ζ δ 1 x = ∫ y, (∫ y', g (y + y') ∂gaussianReal 0 1) ^ 2
        ∂gaussianReal 0 1 ∧
      parisiDerivSecondMoment f (r + 2) ζ δ 0 x = (∫ z : ℝ × ℝ, g (z.1 + z.2)
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) ^ 2 := by
  obtain ⟨hV, hVD, -⟩ := deriv_parisiRecursion hf hD r (fun p => ζ (p + 2)) fun p => δ (p + 2)
  have hgm : Measurable g := by
    rw [funext hg']
    exact (measurable_deriv _).comp (by fun_prop)
  have hgD (y : ℝ) : |g y| ≤ D := hg' y ▸ hVD _
  have hg (y y' : ℝ) : g (y + y') = deriv (parisiRecursion f r (fun p => ζ (p + 2))
      fun p => δ (p + 2)) (x + d * y + d * y') := by rw [hg']; ring_nf
  have e1 (u : ℝ) : deriv (parisiRecursion f (r + 1) (fun p => ζ (p + 1)) fun p => δ (p + 1)) u =
      ∫ y', deriv (parisiRecursion f r (fun p => ζ (p + 2)) fun p => δ (p + 2)) (u + d * y')
        ∂gaussianReal 0 1 := by
    have h : deriv (parisiRecursion f (r + 1) (fun p => ζ (p + 1)) fun p => δ (p + 1)) u = _ :=
      congrFun (deriv_parisiRecursion hV hVD 1 (fun p => ζ (p + 1)) fun p => δ (p + 1)).2.2 u
    rw [parisiRecursionMean_succ] at h
    simpa [h1, hd1, parisiRecursionMean_zero] using h
  have e0 : deriv (parisiRecursion f (r + 2) ζ δ) x = ∫ y, deriv (parisiRecursion f (r + 1)
      (fun p => ζ (p + 1)) fun p => δ (p + 1)) (x + d * y) ∂gaussianReal 0 1 := by
    obtain ⟨hU, hUD, -⟩ := deriv_parisiRecursion hf hD (r + 1) (fun p => ζ (p + 1))
      fun p => δ (p + 1)
    have h : deriv (parisiRecursion f (r + 2) ζ δ) x = _ :=
      congrFun (deriv_parisiRecursion hU hUD 1 ζ δ).2.2 x
    rw [parisiRecursionMean_succ] at h
    simpa [h0, hd0, parisiRecursionMean_zero] using h
  have hi {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ y, |φ y| ≤ C) :
      Integrable (fun z : ℝ × ℝ => φ (z.1 + z.2)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    Integrable.of_bound (hφ.comp (by fun_prop)).aestronglyMeasurable C (ae_of_all _ fun z => hC _)
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_prod _ (hi (φ := fun y => g y ^ 2) (hgm.pow_const 2) (C := D ^ 2) fun y => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgD _) 2),
      parisiDerivSecondMoment_succ_eq_integral f (by omega)]
    simp only [h0, zero_mul, tilted_const', measure_univ, inv_one, one_smul, hd0]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [parisiDerivSecondMoment_succ_eq_integral f (by omega)]
    simp only [zero_add, h1, zero_mul, tilted_const', measure_univ, inv_one, one_smul, hd1,
      parisiDerivSecondMoment_zero, hg]
  · rw [parisiDerivSecondMoment_succ_eq_integral f (by omega)]
    simp only [h0, zero_mul, tilted_const', measure_univ, inv_one, one_smul, hd0,
      parisiDerivSecondMoment_zero, e1, hg]
  · rw [integral_prod _ (hi hgm hgD), parisiDerivSecondMoment_zero, e0]
    simp only [e1, hg]

/-- **Convexity over levels with the weight `0`:** if the levels before `p + 2` have the weight `0`
and equal variances, then the second moment at `p + 1` is at most the mean of the second moments at
`p` and `p + 2`. -/
theorem two_mul_parisiDerivSecondMoment_succ_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) {d : ℝ} : ∀ {p r : ℕ} {ζ δ : ℕ → ℝ}, p + 2 ≤ r →
      (∀ q < p + 2, ζ q = 0) → (∀ q < p + 2, δ q = d) → ∀ x,
        2 * parisiDerivSecondMoment f r ζ δ (p + 1) x ≤
          parisiDerivSecondMoment f r ζ δ (p + 2) x + parisiDerivSecondMoment f r ζ δ p x
  | 0, r, ζ, δ, hr, hζ, hδ, x => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
    obtain ⟨h2, h1, h0⟩ := parisiDerivSecondMoment_add_two_of_eq_zero hf hD r (hζ 0 (by omega))
      (hζ 1 (by omega)) (hδ 0 (by omega)) (hδ 1 (by omega)) x fun _ => rfl
    obtain ⟨-, hVD, -⟩ := deriv_parisiRecursion hf hD r (fun p => ζ (p + 2)) fun p => δ (p + 2)
    simp only [zero_add]
    rw [h2, h1, h0, integral_sq_add_sq_integral_eq (gaussianReal 0 1)
      (h := fun z : ℝ × ℝ => deriv (parisiRecursion f r (fun p => ζ (p + 2)) fun p => δ (p + 2))
        (x + d * (z.1 + z.2))) ((measurable_deriv _).comp (by fun_prop)) (fun z => hVD _)
      fun y y' => by rw [add_comm y]]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  | p + 1, r + 1, ζ, δ, hr, hζ, hδ, x => by
    have ih := two_mul_parisiDerivSecondMoment_succ_le hf hD (p := p) (r := r)
      (ζ := fun q => ζ (q + 1)) (δ := fun q => δ (q + 1)) (by omega) (fun q hq => hζ _ (by omega))
      fun q hq => hδ _ (by omega)
    have hi (q : ℕ) : Integrable (fun y => parisiDerivSecondMoment f r (fun q => ζ (q + 1))
        (fun q => δ (q + 1)) q (x + δ 0 * y)) (gaussianReal 0 1) :=
      Integrable.of_bound ((measurable_parisiDerivSecondMoment hf.continuous.measurable _ _ _
        _).comp (by fun_prop)).aestronglyMeasurable (D ^ 2) (ae_of_all _ fun y => by
          rw [Real.norm_of_nonneg (parisiDerivSecondMoment_nonneg _ _ _ _ _ _)]
          exact parisiDerivSecondMoment_le hf hD _ _ _ _ _)
    rw [show p + 1 + 2 = p + 2 + 1 by ring, parisiDerivSecondMoment_succ_eq_integral f (by omega),
      parisiDerivSecondMoment_succ_eq_integral f (by omega),
      parisiDerivSecondMoment_succ_eq_integral f (by omega)]
    simp only [hζ 0 (by omega), zero_mul, tilted_const', measure_univ, inv_one, one_smul]
    rw [← integral_const_mul, ← integral_add (hi _) (hi _)]
    exact integral_mono ((hi _).const_mul 2) ((hi _).add (hi _)) fun y => ih _

/-- For an even terminal function the second moment grows at least linearly over levels with the
weight `0` and equal variances. -/
theorem mul_parisiDerivSecondMoment_le (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hfe : f.Even) {d : ℝ} {p q r : ℕ} {ζ δ : ℕ → ℝ} (hpq : p ≤ q) (hq : q ≤ r)
    (hζ : ∀ j < q, ζ j = 0) (hδ : ∀ j < q, δ j = d) :
    q * parisiDerivSecondMoment f r ζ δ p 0 ≤ p * parisiDerivSecondMoment f r ζ δ q 0 := by
  have h0 : parisiDerivSecondMoment f r ζ δ 0 0 = 0 := by
    rw [parisiDerivSecondMoment_zero, (parisiRecursion_neg hfe r ζ δ).deriv.map_zero]
    simp
  have hstep : ∀ j < q, (j + 1) * parisiDerivSecondMoment f r ζ δ j 0 ≤
      j * parisiDerivSecondMoment f r ζ δ (j + 1) 0 := fun j => by
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := mul_le_mul_of_nonneg_left (two_mul_parisiDerivSecondMoment_succ_le hf hD
        (p := j) (r := r) (ζ := ζ) (δ := δ) (d := d) (by omega) (fun i hi => hζ i (by omega))
        (fun i hi => hδ i (by omega)) 0) (by positivity : (0 : ℝ) ≤ j + 1)
      push_cast
      linarith
  induction q, hpq using Nat.le_induction with
  | base => exact le_rfl
  | succ q hpq ih =>
    rcases q.eq_zero_or_pos with rfl | hq0
    · rw [Nat.le_zero.1 hpq, h0]
      simp
    have h1 := ih (by omega) (fun j hj => hζ j (by omega)) (fun j hj => hδ j (by omega))
      fun j hj => hstep j (by omega)
    have h2 := mul_le_mul_of_nonneg_left (hstep q (by omega)) (p.cast_nonneg (α := ℝ))
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ q + 1)
    refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hq0 : (0 : ℝ) < q)
    push_cast
    linarith

/-- The first `2 m` levels with the weight `0` and the variance `e` can be replaced by two levels
with the variance `m e`. -/
private theorem exists_parisiDerivSecondMoment_eq_two_levels (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) {m n : ℕ} {ζ : ℕ → ℝ} (hζ : ∀ j < 2 * m, ζ j = 0) {e : ℝ}
    (he : 0 ≤ e) :
    ∃ ζ' δ' : ℕ → ℝ, (∀ k < 2, ζ' k = 0) ∧ (∀ k, ζ' (k + 2) = ζ (2 * m + k)) ∧
      (∀ k < 2, δ' k = √(m * e)) ∧
      parisiDerivSecondMoment f (2 * m + n) ζ (fun _ => √e) (2 * m) =
        parisiDerivSecondMoment f (n + 2) ζ' δ' 2 ∧
      parisiDerivSecondMoment f (2 * m + n) ζ (fun _ => √e) m =
        parisiDerivSecondMoment f (n + 2) ζ' δ' 1 := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, b = fun k => if k < 2 then k * m else 2 * m + (k - 2) := ⟨_, rfl⟩
  obtain ⟨ζ', hζ'⟩ : ∃ ζ' : ℕ → ℝ, ζ' = fun k => if k < 2 then 0 else ζ (2 * m + (k - 2)) :=
    ⟨_, rfl⟩
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℕ → ℝ, δ' = fun k => if k < 2 then √(m * e) else √e := ⟨_, rfl⟩
  have hblock {k : ℕ} (hk : k ≤ n + 2) := parisiDerivSecondMoment_eq_of_blocks hf hD hk (b := b)
    (by simp [hb]) (ζ := ζ') (δ := δ') (ζ' := ζ) (δ' := fun _ => √e) (fun k _ => ?_)
    (fun k _ j hj => ?_) fun k _ => ?_
  · have h2 := hblock (k := 2) (by omega)
    have h1 := hblock (k := 1) (by omega)
    simp only [hb, lt_irrefl, ite_false, Nat.sub_self, add_zero, Nat.one_lt_two, ite_true, one_mul,
      show ¬ n + 2 < 2 by omega, Nat.add_sub_cancel] at h1 h2
    exact ⟨ζ', δ', fun k hk => by rw [hζ']; exact ite_eq_left hk, fun k => by simp [hζ'],
      fun k hk => by rw [hδ']; exact ite_eq_left hk, h2, h1⟩
  · simp only [hb]
    split_ifs with h1 h2 h2
    · exact Nat.mul_le_mul_right m k.le_succ
    · interval_cases k <;> simp at h2 ⊢; omega
    · omega
    · omega
  · simp only [hb, hζ', Finset.mem_Ico] at hj ⊢
    split_ifs with h1
    · refine hζ j (hj.2.trans_le ?_)
      interval_cases k <;> simp; omega
    · rw [ite_eq_right h1, ite_eq_right (by omega)] at hj
      congr 1
      omega
  · simp only [hb, hδ']
    split_ifs with h1 h2 h2
    · simp only [Finset.sum_const, Nat.card_Ico, ← Nat.sub_mul, Nat.add_sub_cancel_left, one_mul,
        Real.sq_sqrt he, Real.sq_sqrt (show 0 ≤ m * e by positivity), nsmul_eq_mul]
    · obtain rfl : k = 1 := by omega
      simp only [Finset.sum_const, Nat.card_Ico, Real.sq_sqrt he,
        Real.sq_sqrt (show 0 ≤ m * e by positivity), nsmul_eq_mul]
      congr 2
      omega
    · omega
    · rw [Finset.sum_const, Nat.card_Ico, show 2 * m + (k + 1 - 2) - (2 * m + (k - 2)) = 1 by omega,
        one_smul]

/-- The second moments after `m` and after `2 m` levels with the weight `0` and the variance `e` in
terms of one odd function. -/
private theorem exists_odd_parisiDerivSecondMoment_eq (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hfe : f.Even) {m r : ℕ} (hm : 2 * m ≤ r) {ζ : ℕ → ℝ}
    (hζ : ∀ j < 2 * m, ζ j = 0) (hζ01 : ∀ j < r, ζ j ∈ Icc (0 : ℝ) 1) {e : ℝ} (he : 0 ≤ e)
    (heT : m * e ≤ T) :
    ∃ h : ℝ → ℝ, h.Odd ∧ (∀ x, |h x| ≤ D) ∧ LipschitzWith ((D₂ + D ^ 2) * √T).toNNReal h ∧
      parisiDerivSecondMoment f r ζ (fun _ => √e) (2 * m) 0 = ∫ z : ℝ × ℝ, h (z.1 + z.2) ^ 2
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) ∧
      parisiDerivSecondMoment f r ζ (fun _ => √e) m 0 =
        ∫ y, (∫ y', h (y + y') ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨ζ', δ', hζ', hζ'', hδ', h2, h1⟩ :=
    exists_parisiDerivSecondMoment_eq_two_levels (n := n) hf hD hζ he
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun y => deriv (parisiRecursion f n (fun p => ζ' (p + 2))
      fun p => δ' (p + 2)) (0 + √(m * e) * y) := ⟨_, rfl⟩
  obtain ⟨g2, g1, -⟩ := parisiDerivSecondMoment_add_two_of_eq_zero hf hD n (ζ := ζ') (δ := δ')
    (hζ' 0 two_pos) (hζ' 1 one_lt_two) (d := √(m * e)) (hδ' 0 two_pos) (hδ' 1 one_lt_two) 0
    (congrFun hg)
  rw [h2, h1]
  refine ⟨g, ?_, ?_, ?_, g2, g1⟩ <;> rw [hg]
  · intro x
    simp only [zero_add, mul_neg]
    exact (parisiRecursion_neg hfe n _ _).deriv _
  · exact fun x => (deriv_parisiRecursion hf hD n _ _).2.1 _
  · obtain ⟨-, -, h3, -⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ n
      (fun p => ζ' (p + 2)) fun p => δ' (p + 2)
    have h4 := abs_deriv_deriv_parisiRecursion_le_add_sq hf hD hf' hD₂ n
      (fun p => ζ' (p + 2)) (fun p => δ' (p + 2)) fun p hp => by
        exact hζ'' p ▸ hζ01 (2 * m + p) (by omega)
    have hL : 0 ≤ D₂ + D ^ 2 := (abs_nonneg _).trans (h4 0)
    have h5 := (h3.lipschitzWith_of_abs_deriv_le h4).comp
      (LipschitzWith.of_dist_le_mul (K := (√T).toNNReal) (f := fun y => 0 + √(m * e) * y)
        fun y z => by
          simp only [zero_add, Real.dist_eq, ← mul_sub, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg _), Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
          gcongr)
    rwa [← Real.toNNReal_mul hL] at h5

section Limit

variable (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
  (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hfe : f.Even) (hw : MonotoneOn w (Icc 0 T))
  (hw01 : MapsTo w (Icc 0 T) (Icc 0 1)) (hT : 0 < T) {s t : ℝ} (hs : s ∈ Icc 0 T)
  (hw0 : ∀ u ∈ Ico 0 s, w u = 0)

/-- The levels before the time `s` have the weight `0`. -/
private theorem weight_grid_eq_zero {N : ℕ} (hT : 0 < T) (hs : 0 ≤ s)
    (hw0 : ∀ u ∈ Ico 0 s, w u = 0) {j : ℕ} (hj : j < ⌊s / (T / N)⌋₊) : w (j * (T / N)) = 0 := by
  refine hw0 _ ⟨by positivity, ?_⟩
  rcases (div_nonneg hT.le N.cast_nonneg).eq_or_lt with h | h
  · rw [← h] at hj
    simp at hj
  · have h1 := Nat.floor_le (div_nonneg hs h.le)
    have h2 : (j : ℝ) + 1 ≤ ⌊s / (T / N)⌋₊ := by exact_mod_cast hj
    exact (lt_div_iff₀ h).1 (by linarith)

private theorem natCast_mul_div_le {N j : ℕ} (hT : 0 ≤ T) (hj : j ≤ N) : j * (T / N) ≤ T := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa using hT
  · rw [mul_div_assoc', div_le_iff₀ (Nat.cast_pos.2 hN), mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hj) hT

private theorem natFloor_grid_le {N : ℕ} (hT : 0 < T) (hs : s ≤ T) : ⌊s / (T / N)⌋₊ ≤ N := by
  refine Nat.floor_le_of_le ?_
  rw [div_div_eq_mul_div]
  exact div_le_of_le_mul₀ hT.le N.cast_nonneg (by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hs N.cast_nonneg)

include hf hD hf' hD₂ hfe hw hw01 hT hs hw0

/-- **While the weight is `0`, the second moment `G` grows at least linearly:** `s G t ≤ t G s` for
`t ≤ s`, if the terminal function is even. -/
theorem parisiDerivSecondMomentOfWeight_mul_le_of_eq_zero (ht : 0 ≤ t) (hts : t ≤ s) :
    s * parisiDerivSecondMomentOfWeight f T w t ≤ t * parisiDerivSecondMomentOfWeight f T w s := by
  have hfl {u : ℝ} (hu : 0 ≤ u) :
      Tendsto (fun N : ℕ => (⌊u / (T / N)⌋₊ : ℝ) / N) atTop (𝓝 (u / T)) := by
    refine (tendsto_natFloor_mul_natCast_div (div_nonneg hu hT.le)).congr fun N => ?_
    rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  have h1 := (hfl hs.1).mul (tendsto_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw hw01
    ⟨ht, hts.trans hs.2⟩)
  have h2 := (hfl ht).mul (tendsto_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw hw01 hs)
  have h3 := le_of_tendsto_of_tendsto' h1 h2 fun N => by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_parisiDerivSecondMoment_le hf hD hfe
      (Nat.floor_mono (div_le_div_of_nonneg_right hts (by positivity)))
      (natFloor_grid_le hT hs.2) (fun j hj => weight_grid_eq_zero hT hs.1 hw0 hj) fun _ _ => rfl)
        N.cast_nonneg
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at h3
  exact (div_le_div_iff_of_pos_right hT).1 h3

/-- **While the weight is `0`, the growth is not linear:** `2 G (s / 2) < G s` if `G s > 0` and the
terminal function is even with bounded derivative. -/
theorem two_mul_parisiDerivSecondMomentOfWeight_half_lt
    (hpos : 0 < parisiDerivSecondMomentOfWeight f T w s) :
    2 * parisiDerivSecondMomentOfWeight f T w (s / 2) <
      parisiDerivSecondMomentOfWeight f T w s := by
  by_contra! hcon
  have hs2 : s / 2 ∈ Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩
  have l1 := tendsto_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw hw01 hs2
  have l2 := tendsto_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw hw01 hs
  have hq (N : ℕ) : 2 * ⌊s / 2 / (T / N)⌋₊ ≤ ⌊s / (T / N)⌋₊ := by
    refine Nat.le_floor ?_
    have := Nat.floor_le (div_nonneg hs2.1 (div_nonneg hT.le N.cast_nonneg))
    push_cast
    linarith [show s / 2 / (T / N) = s / (T / N) / 2 by ring]
  have hqN (N : ℕ) : ⌊s / (T / N)⌋₊ ≤ N := natFloor_grid_le hT hs.2
  have hw01' {N j : ℕ} (hj : j < N) : w (j * (T / N)) ∈ Icc (0 : ℝ) 1 :=
    hw01 ⟨by positivity, natCast_mul_div_le hT.le hj.le⟩
  have hh (N : ℕ) := exists_odd_parisiDerivSecondMoment_eq (T := T) hf hD hf' hD₂ hfe
    ((hq N).trans (hqN N)) (ζ := fun p => w (p * (T / N)))
    (fun j hj => weight_grid_eq_zero hT hs.1 hw0 (hj.trans_le (hq N))) (fun j hj => hw01' hj)
    (div_nonneg hT.le N.cast_nonneg)
      (natCast_mul_div_le hT.le (by have := hq N; have := hqN N; omega))
  choose h hodd hhD hhL h2 h1 using hh
  have hle (N : ℕ) : ∫ z : ℝ × ℝ, h N (z.1 + z.2) ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) ≤
      parisiDerivSecondMoment f N (fun p => w (p * (T / N))) (fun _ => √(T / N))
        ⌊s / (T / N)⌋₊ 0 := by
    rw [← h2]
    exact sub_nonneg.1 (parisiDerivSecondMoment_sub_mem_Icc hf hD hf' hD₂
      (abs_deriv_deriv_parisiRecursion_le_add_sq hf hD hf' hD₂) (hq N) (hqN N)
      (fun j hj => hw01' hj) _ 0).1
  have hneg : (gaussianReal 0 1).map (fun y => -y) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hge (N : ℕ) : 2 * ∫ y, (∫ y', h N (y + y') ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1 ≤
      ∫ z : ℝ × ℝ, h N (z.1 + z.2) ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [integral_sq_comp_add_eq_of_odd hneg (hhL N).continuous (hodd N) (hhD N)]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  simp only [h1] at l1
  have l3 := l2.sub (l1.const_mul 2)
  have l4 := tendsto_zero_of_tendsto_second_moment_remainder hneg hodd hhD hhL
    (squeeze_zero (fun N => sub_nonneg.2 (hge N)) (fun N => sub_le_sub_right (hle N) _)
      (by rwa [sub_eq_zero.2 (le_antisymm hcon (sub_nonneg.1 (ge_of_tendsto' l3 fun N =>
        sub_nonneg.2 ((hge N).trans (hle N)))))] at l3))
  have l5 : Tendsto (fun N => ∫ z : ℝ × ℝ, h N (z.1 + z.2) ^ 2
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence
      (μ := (gaussianReal 0 1).prod (gaussianReal 0 1)) (f := fun _ => (0 : ℝ))
      (F := fun N (z : ℝ × ℝ) => h N (z.1 + z.2) ^ 2) (fun _ => D ^ 2)
      (fun N => (((hhL N).continuous.comp (by fun_prop)).pow 2).aestronglyMeasurable)
      (integrable_const _) (fun N => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hhD N _) 2)
      (ae_of_all _ fun z => by simpa using (l4 (z.1 + z.2)).pow 2)
    simpa using this
  exact (hpos.trans_le hcon).not_ge (le_of_tendsto_of_tendsto' (l1.const_mul 2) l5 hge)

end Limit

end SpinGlasses
