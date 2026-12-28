/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpSqBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance

/-!
# Tails and moments of a two-replica observable from an exponential moment

Let `ω ↦ ν ω` be a family of probability measures and `s ≥ 0` a function on the state space with
`𝔼 ∫ exp s ∂(ν ω) ≤ exp (L n)`, where `n ≥ 1`. If a nonnegative observable `D` of the replicas
satisfies `D σ ≤ c (s (σ a) / n + s (σ b) / n) / 2 + Q`, then it exceeds `c (L + 5) + Q` with
quenched probability at most `exp (-4 n)`, and its fourth and eighth quenched moments are bounded
uniformly in `n`. This is the argument for Eqs. (3.97), (3.98) and (3.104) of Talagrand,
*Spin Glasses*, Vol. I.

## Main statements

* `MeasureTheory.integral_integral_pi_tail_and_pow_le_of_exp_moment`: for a general observable.
* `MeasureTheory.integral_integral_pi_overlap_tail_and_pow_le_of_exp_moment`: for the centred
  overlap of two replicas in an inner product space.
* `MeasureTheory.integrable_and_integral_pi_prod_sq_le_of_exp_sq`: the square of a product of
  variables read on a nonempty finite family of replicas, from exponential square moments.
-/

@[expose] public section

open scoped Real RealInnerProductSpace

namespace MeasureTheory

/-- **The average of two exponentials bounds a replica observable**: if
`0 ≤ Y σ ≤ A + B (exp (s (σ a)) + exp (s (σ b)))` and `𝔼 ∫ exp s ∂(ν ω) ≤ M`, then the quenched
average of `Y` is at most `A + 2 B M`. -/
private theorem integral_integral_pi_le_of_le_exp_add_exp {Ω α R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype R] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Ω → Measure α} [∀ ω, IsProbabilityMeasure (ν ω)] {s : α → ℝ}
    (hsi : ∀ ω, Integrable (fun x => Real.exp (s x)) (ν ω))
    (hEi : Integrable (fun ω => ∫ x, Real.exp (s x) ∂(ν ω)) P) {M : ℝ}
    (hE : ∫ ω, ∫ x, Real.exp (s x) ∂(ν ω) ∂P ≤ M) (a b : R) {Y : (R → α) → ℝ}
    (hYν : Measurable fun ω => ∫ σ, Y σ ∂(Measure.pi fun _ : R => ν ω))
    (hY0 : ∀ σ, 0 ≤ Y σ) {A B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ σ, Y σ ≤ A + B * (Real.exp (s (σ a)) + Real.exp (s (σ b)))) :
    Integrable (fun ω => ∫ σ, Y σ ∂(Measure.pi fun _ : R => ν ω)) P ∧
      ∫ ω, ∫ σ, Y σ ∂(Measure.pi fun _ : R => ν ω) ∂P ≤ A + 2 * B * M := by
  have hin (ω : Ω) : ∫ σ, Y σ ∂(Measure.pi fun _ : R => ν ω) ≤
      A + 2 * B * ∫ x, Real.exp (s x) ∂(ν ω) := by
    have hi (i : R) : Integrable (fun σ : R → α => Real.exp (s (σ i)))
        (Measure.pi fun _ : R => ν ω) :=
      (measurePreserving_eval (fun _ : R => ν ω) i).integrable_comp_of_integrable (hsi ω)
    have he (i : R) := integral_pi_eval (ν ω) i (fun x => Real.exp (s x))
      (hsi ω).aestronglyMeasurable
    have hsum := ((hi a).add (hi b)).const_mul B
    have hdom := (integrable_const A).add hsum
    refine (integral_mono_of_nonneg (ae_of_all _ hY0) hdom (ae_of_all _ hle)).trans_eq ?_
    refine (integral_add (integrable_const A) hsum).trans ?_
    rw [integral_const_mul, integral_add' (hi a) (hi b), he a, he b]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have hmaj : Integrable (fun ω => A + 2 * B * ∫ x, Real.exp (s x) ∂(ν ω)) P :=
    (integrable_const A).add (hEi.const_mul (2 * B))
  have hYw := hmaj.mono' hYν.aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (integral_nonneg hY0)]
    exact hin ω)
  refine ⟨hYw, (integral_mono hYw hmaj hin).trans ?_⟩
  rw [integral_add (integrable_const A) (hEi.const_mul _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  gcongr

/-- The eighth power of `x / n` is dominated by an exponential. -/
private theorem div_pow_eight_le_exp {L n x : ℝ} (hL : 0 ≤ L) (hn : 1 ≤ n) (hx : 0 ≤ x) :
    (x / n) ^ 8 ≤ 2 ^ 7 * (L ^ 8 + 8 ^ 8 * Real.exp (-(L * n)) * Real.exp x) := by
  have hn0 : 0 < n := one_pos.trans_le hn
  set m : ℝ := max (x - L * n) 0 with hm
  have hm8 : m ^ 8 ≤ 8 ^ 8 * (Real.exp (-(L * n)) * Real.exp x) := by
    rw [← Real.exp_add, neg_add_eq_sub]
    rcases le_total (x - L * n) 0 with h0 | h0
    · rw [hm, max_eq_right h0, zero_pow (by norm_num)]
      positivity
    · rw [hm, max_eq_left h0]
      simpa using Real.pow_le_natCast_pow_mul_exp h0 8
  have hxm : x ≤ L * n + m := by linarith [le_max_left (x - L * n) 0]
  have h1 : x ^ 8 ≤ 2 ^ 7 * ((L * n) ^ 8 + m ^ 8) :=
    (pow_le_pow_left₀ hx hxm 8).trans (add_pow_le (mul_nonneg hL hn0.le) (le_max_right _ _) 8)
  rw [div_pow, div_le_iff₀ (by positivity), mul_assoc]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [add_mul, ← mul_pow, mul_assoc (8 ^ 8 : ℝ)]
  exact add_le_add le_rfl (hm8.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn)))

/-- The eighth power of a number below the average of `u / n` and `w / n`, up to factors, is
dominated by the exponentials of `u` and `w`. -/
private theorem pow_eight_le_exp_add_exp {L n c Q u w D : ℝ} (hL : 0 ≤ L) (hn : 1 ≤ n)
    (hc : 0 < c) (hQ : 0 ≤ Q) (hu : 0 ≤ u) (hw : 0 ≤ w) (hD0 : 0 ≤ D)
    (hD : D ≤ c * ((u / n + w / n) / 2) + Q) :
    D ^ 8 ≤ 2 ^ 7 * (2 ^ 7 * c ^ 8 * L ^ 8 + Q ^ 8) +
      2 ^ 13 * c ^ 8 * 8 ^ 8 * Real.exp (-(L * n)) * (Real.exp u + Real.exp w) := by
  have hu0 : 0 ≤ u / n := div_nonneg hu (zero_le_one.trans hn)
  have hw0 : 0 ≤ w / n := div_nonneg hw (zero_le_one.trans hn)
  have h1 := (pow_le_pow_left₀ hD0 hD 8).trans (add_pow_le (by positivity) hQ 8)
  have h2 : ((u / n + w / n) / 2) ^ 8 ≤ ((u / n) ^ 8 + (w / n) ^ 8) / 2 := by
    rw [div_pow _ (2 : ℝ), div_le_iff₀ (by positivity)]
    exact (add_pow_le hu0 hw0 8).trans_eq (by ring)
  have h3 := mul_le_mul_of_nonneg_left (h2.trans (div_le_div_of_nonneg_right (add_le_add
    (div_pow_eight_le_exp hL hn hu) (div_pow_eight_le_exp hL hn hw)) zero_le_two))
    (pow_nonneg hc.le 8)
  rw [← mul_pow] at h3
  refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add h3 le_rfl) (by positivity)).trans_eq ?_)
  ring

/-- If the average of `u / n` and `w / n` is at least `K`, then `exp u + exp w ≥ exp (K n)`. -/
private theorem one_le_exp_neg_mul_exp_add_exp {K n u w : ℝ} (hn : 0 < n)
    (h : K ≤ (u / n + w / n) / 2) :
    1 ≤ Real.exp (-(K * n)) * (Real.exp u + Real.exp w) := by
  have hmax : K * n ≤ u ∨ K * n ≤ w := by
    rw [← add_div, div_div, le_div_iff₀ (by positivity)] at h
    by_contra! hcon
    linarith [hcon.1, hcon.2]
  have hexp : Real.exp (K * n) ≤ Real.exp u + Real.exp w := by
    rcases hmax with h | h
    · exact (Real.exp_le_exp.2 h).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.2 h).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  calc (1 : ℝ) = Real.exp (-(K * n)) * Real.exp (K * n) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le

/-- Tail and fourth and eighth moment bounds for a replica observable `D` dominated by
`c (s (σ a) / n + s (σ b) / n) / 2 + Q`, from the exponential moment
`𝔼 ∫ exp s ∂(ν ω) ≤ exp (L n)`. -/
theorem integral_integral_pi_tail_and_pow_le_of_exp_moment {Ω α R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype R] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Ω → Measure α) [∀ ω, IsProbabilityMeasure (ν ω)]
    (hν : ∀ Y : (R → α) → ℝ, Measurable Y →
      Measurable fun ω => ∫ σ, Y σ ∂(Measure.pi fun _ : R => ν ω))
    {s : α → ℝ} (hs0 : ∀ x, 0 ≤ s x) (hsi : ∀ ω, Integrable (fun x => Real.exp (s x)) (ν ω))
    (hEi : Integrable (fun ω => ∫ x, Real.exp (s x) ∂(ν ω)) P)
    {L n : ℝ} (hL : 0 ≤ L) (hn : 1 ≤ n)
    (hE : ∫ ω, ∫ x, Real.exp (s x) ∂(ν ω) ∂P ≤ Real.exp (L * n))
    (a b : R) {D : (R → α) → ℝ} (hDm : Measurable D) (hD0 : ∀ σ, 0 ≤ D σ) {c Q : ℝ}
    (hc : 0 < c) (hQ : 0 ≤ Q) (hD : ∀ σ, D σ ≤ c * ((s (σ a) / n + s (σ b) / n) / 2) + Q) :
    (∀ K : ℝ, c * (L + 5) + Q < K →
      Integrable (fun ω => ∫ σ, {τ | K ≤ D τ}.indicator (fun _ => (1 : ℝ)) σ
          ∂(Measure.pi fun _ : R => ν ω)) P ∧
        ∫ ω, ∫ σ, {τ | K ≤ D τ}.indicator (fun _ => (1 : ℝ)) σ
          ∂(Measure.pi fun _ : R => ν ω) ∂P ≤ Real.exp (-4 * n)) ∧
      (Integrable (fun ω => ∫ σ, D σ ^ 4 ∂(Measure.pi fun _ : R => ν ω)) P ∧
        ∫ ω, ∫ σ, D σ ^ 4 ∂(Measure.pi fun _ : R => ν ω) ∂P ≤
          1 + 2 ^ 7 * (2 ^ 7 * c ^ 8 * (8 ^ 8 + L ^ 8) + Q ^ 8)) ∧
      Integrable (fun ω => ∫ σ, D σ ^ 8 ∂(Measure.pi fun _ : R => ν ω)) P ∧
        ∫ ω, ∫ σ, D σ ^ 8 ∂(Measure.pi fun _ : R => ν ω) ∂P ≤
          2 ^ 7 * (2 ^ 7 * c ^ 8 * (8 ^ 8 + L ^ 8) + Q ^ 8) := by
  have hn0 : 0 < n := one_pos.trans_le hn
  -- every bound reduces to the average of `exp (s (σ a)) + exp (s (σ b))`
  have hbound {Y : (R → α) → ℝ} (hY : Measurable Y) (hY0 : ∀ σ, 0 ≤ Y σ) {A B : ℝ} (hB : 0 ≤ B)
      (hle : ∀ σ, Y σ ≤ A + B * (Real.exp (s (σ a)) + Real.exp (s (σ b)))) :=
    integral_integral_pi_le_of_le_exp_add_exp hsi hEi hE a b (hν Y hY) hY0 hB hle
  have hD8 (σ : R → α) := pow_eight_le_exp_add_exp hL hn hc hQ (hs0 (σ a)) (hs0 (σ b)) (hD0 σ)
    (hD σ)
  have hexp : Real.exp (-(L * n)) * Real.exp (L * n) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h8 := hbound (hDm.pow_const 8) (fun σ => pow_nonneg (hD0 σ) 8) (by positivity) hD8
  have h48 (σ : R → α) : D σ ^ 4 ≤ 1 + D σ ^ 8 := by
    nlinarith [sq_nonneg (D σ ^ 4 - 1), pow_nonneg (hD0 σ) 8]
  have hD4 (σ : R → α) :=
    ((h48 σ).trans (add_le_add le_rfl (hD8 σ))).trans_eq (add_assoc _ _ _).symm
  have h4 := hbound (hDm.pow_const 4) (fun σ => pow_nonneg (hD0 σ) 4) (by positivity) hD4
  refine ⟨fun K hK => ?_, ⟨h4.1, h4.2.trans_eq ?_⟩, h8.1, h8.2.trans_eq ?_⟩
  · have htail := hbound (measurable_const.indicator (measurableSet_le measurable_const hDm))
      (fun σ => Set.indicator_nonneg (fun _ _ => zero_le_one) σ)
      (Real.exp_pos (-((L + 5) * n))).le (A := 0) fun σ => by
        rw [zero_add]
        refine Set.indicator_apply_le' (fun hσ => one_le_exp_neg_mul_exp_add_exp hn0 ?_)
          fun _ => by positivity
        have h0 : K ≤ D σ := hσ
        exact le_of_mul_le_mul_left (by linarith [hD σ]) hc
    refine ⟨htail.1, htail.2.trans ?_⟩
    have h2 : (2 : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp n]
    rw [zero_add, mul_assoc, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  · linear_combination (2 ^ 14 * c ^ 8 * 8 ^ 8) * hexp
  · linear_combination (2 ^ 14 * c ^ 8 * 8 ^ 8) * hexp

/-- The bounds of `integral_integral_pi_tail_and_pow_le_of_exp_moment` for the centred overlap
`|⟪X (σ a), X (σ b)⟫ / n - m|` of two replicas, with `|m| ≤ Q`, when `‖X x‖² ≤ c s x` and
`𝔼 ∫ exp s ∂(ν ω) ≤ exp (L n)`. A single moment bound thus serves every contraction `X`. -/
theorem integral_integral_pi_overlap_tail_and_pow_le_of_exp_moment {Ω α R F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Ω → Measure α)
    [∀ ω, IsProbabilityMeasure (ν ω)]
    (hν : ∀ Y : (R → α) → ℝ, Measurable Y →
      Measurable fun ω => ∫ σ, Y σ ∂(Measure.pi fun _ : R => ν ω))
    {X : α → F} (hX : Measurable X) {s : α → ℝ} {c : ℝ} (hc : 0 < c)
    (hXs : ∀ x, ‖X x‖ ^ 2 ≤ c * s x)
    (hsi : ∀ ω, Integrable (fun x => Real.exp (s x)) (ν ω))
    (hEi : Integrable (fun ω => ∫ x, Real.exp (s x) ∂(ν ω)) P)
    {L n : ℝ} (hL : 0 ≤ L) (hn : 1 ≤ n)
    (hE : ∫ ω, ∫ x, Real.exp (s x) ∂(ν ω) ∂P ≤ Real.exp (L * n))
    (a b : R) {m Q : ℝ} (hm : |m| ≤ Q) {D : (R → α) → ℝ}
    (hD : D = fun σ => |n⁻¹ * ⟪X (σ a), X (σ b)⟫ - m|) :
    (∀ K : ℝ, c * (L + 5) + Q < K →
      Integrable (fun ω => ∫ σ, {τ | K ≤ D τ}.indicator (fun _ => (1 : ℝ)) σ
          ∂(Measure.pi fun _ : R => ν ω)) P ∧
        ∫ ω, ∫ σ, {τ | K ≤ D τ}.indicator (fun _ => (1 : ℝ)) σ
          ∂(Measure.pi fun _ : R => ν ω) ∂P ≤ Real.exp (-4 * n)) ∧
      (Integrable (fun ω => ∫ σ, D σ ^ 4 ∂(Measure.pi fun _ : R => ν ω)) P ∧
        ∫ ω, ∫ σ, D σ ^ 4 ∂(Measure.pi fun _ : R => ν ω) ∂P ≤
          1 + 2 ^ 7 * (2 ^ 7 * c ^ 8 * (8 ^ 8 + L ^ 8) + Q ^ 8)) ∧
      Integrable (fun ω => ∫ σ, D σ ^ 8 ∂(Measure.pi fun _ : R => ν ω)) P ∧
        ∫ ω, ∫ σ, D σ ^ 8 ∂(Measure.pi fun _ : R => ν ω) ∂P ≤
          2 ^ 7 * (2 ^ 7 * c ^ 8 * (8 ^ 8 + L ^ 8) + Q ^ 8) := by
  subst hD
  have hn0 : 0 < n := one_pos.trans_le hn
  have hDm : Measurable fun σ : R → α => |n⁻¹ * ⟪X (σ a), X (σ b)⟫ - m| :=
    continuous_abs.measurable.comp
      ((((hX.comp (measurable_pi_apply a)).inner
        (hX.comp (measurable_pi_apply b))).const_mul _).sub_const _)
  refine integral_integral_pi_tail_and_pow_le_of_exp_moment P ν hν
    (fun x => nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hXs x)) hc) hsi hEi hL hn hE a b
    hDm (fun _ => abs_nonneg _) hc ((abs_nonneg m).trans hm) fun σ => ?_
  have hinner : |⟪X (σ a), X (σ b)⟫| ≤ c * ((s (σ a) + s (σ b)) / 2) := by
    nlinarith [abs_real_inner_le_norm (X (σ a)) (X (σ b)),
      sq_nonneg (‖X (σ a)‖ - ‖X (σ b)‖), hXs (σ a), hXs (σ b)]
  refine (abs_sub _ _).trans (add_le_add ?_ hm)
  rw [abs_mul, abs_of_pos (inv_pos.2 hn0)]
  refine (mul_le_mul_of_nonneg_left hinner (inv_pos.2 hn0).le).trans_eq ?_
  ring

/-- The square of a product of real variables, read on a nonempty finite family of independent
replicas, possibly with repetitions, is controlled by their exponential square moments. The
replicas can have different state spaces and laws. -/
theorem integrable_and_integral_pi_prod_sq_le_of_exp_sq {I R : Type*} [Fintype I] [Nonempty I]
    [Fintype R] {Γ : R → Type*} [∀ r, MeasurableSpace (Γ r)] (ν : ∀ r, Measure (Γ r))
    [∀ r, IsProbabilityMeasure (ν r)] (a : I → R) {X : ∀ k, Γ (a k) → ℝ}
    (hX : ∀ k, Measurable (X k)) {K : ℝ} (hK : 0 < K)
    (hi : ∀ k, Integrable (fun x => Real.exp (X k x ^ 2 / K)) (ν (a k))) :
    Integrable (fun σ : ∀ r, Γ r => (∏ k, X k (σ (a k))) ^ 2) (Measure.pi ν) ∧
      ∫ σ, (∏ k, X k (σ (a k))) ^ 2 ∂(Measure.pi ν) ≤
        (Fintype.card I - 1).factorial * K ^ Fintype.card I *
          ∑ k, ∫ x, Real.exp (X k x ^ 2 / K) ∂(ν (a k)) := by
  set m := Fintype.card I with hm
  have hm₀ : m ≠ 0 := Fintype.card_ne_zero
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm₀
  let C : ℝ := m.factorial * K ^ m
  have hpow (x : ℝ) : x ^ (2 * m) ≤ C * Real.exp (x ^ 2 / K) :=
    Real.pow_two_mul_le_factorial_mul_exp_sq_div x hK m
  have hpt (σ : ∀ r, Γ r) :
      (∏ k, X k (σ (a k))) ^ 2 ≤ (∑ k, X k (σ (a k)) ^ (2 * m)) / m := by
    have h := prod_abs_le_sum_pow_div_card Finset.univ Finset.univ_nonempty
      fun k => X k (σ (a k)) ^ 2
    have e (k : I) : |X k (σ (a k)) ^ 2| = X k (σ (a k)) ^ 2 := abs_of_nonneg (sq_nonneg _)
    simpa only [e, Finset.card_univ, ← hm, ← pow_mul, Finset.prod_pow] using h
  have hXpow (k : I) : Integrable (fun x => X k x ^ (2 * m)) (ν (a k)) :=
    ((hi k).const_mul C).mono' ((hX k).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (by rw [pow_mul]; positivity)]
        exact hpow (X k x))
  have hev (k : I) : Integrable (fun σ : ∀ r, Γ r => X k (σ (a k)) ^ (2 * m)) (Measure.pi ν) :=
    (measurePreserving_eval ν (a k)).integrable_comp_of_integrable (hXpow k)
  have hsum := integrable_finsetSum Finset.univ fun k _ => hev k
  have hdom := hsum.div_const (m : ℝ)
  have hprod : Integrable (fun σ : ∀ r, Γ r => (∏ k, X k (σ (a k))) ^ 2) (Measure.pi ν) :=
    hdom.mono' ((Finset.measurable_prod _ fun k _ =>
      (hX k).comp (measurable_pi_apply (a k))).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun σ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt σ)
  refine ⟨hprod, (integral_mono hprod hdom hpt).trans ?_⟩
  have heq (k : I) : ∫ σ : ∀ r, Γ r, X k (σ (a k)) ^ (2 * m) ∂(Measure.pi ν) =
      ∫ x, X k x ^ (2 * m) ∂(ν (a k)) :=
    integral_comp_eval (μ := ν) (i := a k) (hXpow k).aestronglyMeasurable
  rw [integral_div, integral_finsetSum _ fun k _ => hev k]
  simp only [heq]
  have h2 (k : I) : ∫ x, X k x ^ (2 * m) ∂(ν (a k)) ≤
      C * ∫ x, Real.exp (X k x ^ 2 / K) ∂(ν (a k)) := by
    rw [← integral_const_mul]
    exact integral_mono (hXpow k) ((hi k).const_mul C) fun x => hpow (X k x)
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => h2 k)
    (Nat.cast_nonneg m)).trans_eq ?_
  have hC : C = m * ((m - 1).factorial * K ^ m) := by
    dsimp only [C]
    rw [← Nat.mul_factorial_pred hm₀, Nat.cast_mul, mul_assoc]
  rw [← Finset.mul_sum, hC, mul_assoc (m : ℝ), mul_div_cancel_left₀ _ hm']

end MeasureTheory
