/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral

/-!
# Three derivatives of a log-partition function with an unbounded energy

Let the energy `g t a` depend on a real parameter `t`, with three derivatives in `t` that are at
most `G a`, `G a ^ 2` and `G a ^ 3` in absolute value. The function `G` can be unbounded. Then
`t ↦ log ∫ exp (g t a) dη` has three derivatives, which are the first three cumulants. If the third
moment of `G` under the Gibbs measure of the parameter `t` is at most `(β (1 + |t|)) ^ 3`, then the
log-partition function is a quadratic polynomial up to an error `52 β ^ 3 |t| ^ 3` for *all* `t`.
This is the expansion that the Lindeberg replacement method needs when the coefficient of the
replaced variable is an unbounded function of the configuration.

## Main results

* `MeasureTheory.hasDerivAt_integral_tilted_of_forall_exists_envelope`: the derivative of the Gibbs
  average of an unbounded observable that depends on the parameter.
* `MeasureTheory.hasDerivAt_log_integral_exp_and_cumulants`: the three derivatives.
* `MeasureTheory.exists_forall_abs_log_integral_exp_sub_quadratic_le_of_moment`: the expansion.

## References

* [S. Chatterjee, *A generalization of the Lindeberg principle*, Ann. Probab. 34, 2006].
-/

public section

open Filter Topology Set

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {η : Measure α} [NeZero η]

/-- **The derivative of the Gibbs average of an unbounded observable that depends on the
parameter.** Let `F r` and the energy `g r` be differentiable in `r`. If `exp (g r)`,
`|∂g| exp (g r)`, `|F| exp (g r)` and `|∂F + F ∂g| exp (g r)` are at most a constant times one
integrable function, for `r` near `t`, then the derivative is `⟨∂F + F ∂g⟩ - ⟨F⟩ ⟨∂g⟩`. -/
theorem hasDerivAt_integral_tilted_of_forall_exists_envelope {g g₁ F F₁ : ℝ → α → ℝ}
    (hm : ∀ t, Measurable (g t)) (hm₁ : ∀ t, Measurable (g₁ t)) (hF : ∀ t, Measurable (F t))
    (hF₁ : ∀ t, Measurable (F₁ t)) (hg : ∀ a t, HasDerivAt (fun r => g r a) (g₁ t a) t)
    (hd : ∀ a t, HasDerivAt (fun r => F r a) (F₁ t a) t) {t K : ℝ} {b : α → ℝ}
    (hb : Integrable b η) (h0 : ∀ r ∈ Metric.ball t 1, ∀ a, Real.exp (g r a) ≤ b a)
    (h1 : ∀ r ∈ Metric.ball t 1, ∀ a, |g₁ r a| * Real.exp (g r a) ≤ b a)
    (h2 : ∀ r ∈ Metric.ball t 1, ∀ a, |F r a| * Real.exp (g r a) ≤ K * b a)
    (h3 : ∀ r ∈ Metric.ball t 1, ∀ a, |F₁ r a + F r a * g₁ r a| * Real.exp (g r a) ≤ K * b a) :
    HasDerivAt (fun r => ∫ a, F r a ∂η.tilted (g r))
      ((∫ a, (F₁ t a + F t a * g₁ t a) ∂η.tilted (g t)) -
        (∫ a, F t a ∂η.tilted (g t)) * ∫ a, g₁ t a ∂η.tilted (g t)) t := by
  have hs : Metric.ball t 1 ∈ 𝓝 t := Metric.ball_mem_nhds t one_pos
  have ht : t ∈ Metric.ball t 1 := Metric.mem_ball_self one_pos
  have habs (x y : ℝ) : ‖x * Real.exp y‖ = |x| * Real.exp y := by
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
  have hi : Integrable (fun a => Real.exp (g t a)) η :=
    hb.mono' (hm t).exp.aestronglyMeasurable (ae_of_all _ fun a => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact h0 t ht a)
  have hZ := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := η)
    (F := fun r a => Real.exp (g r a)) (F' := fun r a => g₁ r a * Real.exp (g r a)) hs
    (.of_forall fun r => (hm r).exp.aestronglyMeasurable) hi
    ((hm₁ t).mul (hm t).exp).aestronglyMeasurable
    (ae_of_all _ fun a r hr => (habs _ _).trans_le (h1 r hr a)) hb
    (ae_of_all _ fun a r _ => (hg a r).exp.congr_deriv (mul_comm _ _))).2
  have hN := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := η)
    (F := fun r a => F r a * Real.exp (g r a))
    (F' := fun r a => (F₁ r a + F r a * g₁ r a) * Real.exp (g r a)) hs
    (.of_forall fun r => ((hF r).mul (hm r).exp).aestronglyMeasurable)
    ((hb.const_mul K).mono' ((hF t).mul (hm t).exp).aestronglyMeasurable
      (ae_of_all _ fun a => (habs _ _).trans_le (h2 t ht a)))
    (((hF₁ t).add ((hF t).mul (hm₁ t))).mul (hm t).exp).aestronglyMeasurable
    (ae_of_all _ fun a r hr => (habs _ _).trans_le (h3 r hr a)) (hb.const_mul K)
    (ae_of_all _ fun a r _ => ((hd a r).mul (hg a r).exp).congr_deriv (by ring))).2
  have h := (hN.div hZ (integral_exp_pos hi).ne')
  simp only [integral_tilted_eq_div]
  refine h.congr_deriv ?_
  have := (integral_exp_pos hi).ne'
  field_simp

/-- **Lower moments from a higher moment.** If the moment of order `n ≠ 0` of `G ≥ 0` is at most
`R ^ n` for a probability measure, then `|∫ F| ≤ c R ^ k` for every `F` with `|F| ≤ c G ^ k` and
`k ≤ n`. -/
theorem abs_integral_le_of_integral_pow_le {μ : Measure α} [IsProbabilityMeasure μ] {G F : α → ℝ}
    (hG : ∀ a, 0 ≤ G a) {n k : ℕ} (hn : n ≠ 0) (hk : k ≤ n) (hi : Integrable (fun a => G a ^ n) μ)
    {R c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c) (hM : ∫ a, G a ^ n ∂μ ≤ R ^ n)
    (hF : ∀ a, |F a| ≤ c * G a ^ k) : |∫ a, F a ∂μ| ≤ c * R ^ k := by
  have h := integral_rpow_le_integral_rpow_rpow (f := G) (p := k) (q := n) (Nat.cast_nonneg k)
    (Nat.cast_le.2 hk) (ae_of_all _ hG) (by simpa only [Real.rpow_natCast] using hi)
  simp only [Real.rpow_natCast] at h
  refine (norm_integral_le_of_norm_le (h.1.const_mul c)
    (ae_of_all _ fun a => (Real.norm_eq_abs _).trans_le (hF a))).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left (h.2.trans ((Real.rpow_le_rpow
    (integral_nonneg fun a => pow_nonneg (hG a) n) hM (by positivity)).trans_eq ?_)) hc
  rw [← Real.rpow_natCast R n, ← Real.rpow_mul hR, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn),
    Real.rpow_natCast]

/-- The bounds for the second and the third derivative of `exp g`, divided by `exp g`. -/
private theorem abs_cumulant_integrands_le {x₁ x₂ x₃ G : ℝ} (h1 : |x₁| ≤ G) (h2 : |x₂| ≤ G ^ 2)
    (h3 : |x₃| ≤ G ^ 3) :
    |x₂ + x₁ ^ 2| ≤ 2 * G ^ 2 ∧ |x₃ + 3 * (x₁ * x₂) + x₁ ^ 3| ≤ 5 * G ^ 3 := by
  have hG := (abs_nonneg _).trans h1
  have e2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have e3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
  have e := mul_le_mul h1 h2 (abs_nonneg _) hG
  rw [← abs_pow] at e2 e3
  rw [← abs_mul] at e
  have a1 := abs_add_le (x₃ + 3 * (x₁ * x₂)) (x₁ ^ 3)
  have a2 := abs_add_le x₃ (3 * (x₁ * x₂))
  rw [abs_mul 3, abs_of_pos (three_pos : (0 : ℝ) < 3)] at a2
  constructor
  · linarith [abs_add_le x₂ (x₁ ^ 2)]
  · linarith

/-- A bound for the third cumulant `m₃ - 3 m₁ m₂ + 2 m₁ ^ 3` in terms of the moments. -/
theorem abs_third_cumulant_le {m₁ m₂ m₃ a b c : ℝ} (h1 : |m₁| ≤ a) (h2 : |m₂| ≤ b)
    (h3 : |m₃| ≤ c) : |m₃ - 3 * (m₁ * m₂) + 2 * m₁ ^ 3| ≤ c + 3 * (a * b) + 2 * a ^ 3 := by
  have e2 := mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have e3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
  rw [← abs_mul] at e2
  rw [← abs_pow] at e3
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul 3, abs_mul 2, abs_of_pos (three_pos : (0 : ℝ) < 3), abs_two]
  linarith

/-- **The three derivatives of a log-partition function** are the first three cumulants of the
derivative of the energy. The derivatives of the energy are at most `G`, `G ^ 2` and `G ^ 3`, where
`G` can be unbounded, but `(1 + G ^ 3) exp (g r)` must have an integrable bound, locally uniformly
in the parameter `r`. -/
theorem hasDerivAt_log_integral_exp_and_cumulants {g g₁ g₂ g₃ : ℝ → α → ℝ}
    (hm : ∀ t, Measurable (g t)) (hm₁ : ∀ t, Measurable (g₁ t)) (hm₂ : ∀ t, Measurable (g₂ t))
    (hm₃ : ∀ t, Measurable (g₃ t)) (hg : ∀ a t, HasDerivAt (fun r => g r a) (g₁ t a) t)
    (hg₁ : ∀ a t, HasDerivAt (fun r => g₁ r a) (g₂ t a) t)
    (hg₂ : ∀ a t, HasDerivAt (fun r => g₂ r a) (g₃ t a) t) {G : α → ℝ}
    (hG₁ : ∀ t a, |g₁ t a| ≤ G a) (hG₂ : ∀ t a, |g₂ t a| ≤ G a ^ 2)
    (hG₃ : ∀ t a, |g₃ t a| ≤ G a ^ 3)
    (hb : ∀ t, ∃ b, Integrable b η ∧
      ∀ r ∈ Metric.ball t 1, ∀ a, (1 + G a ^ 3) * Real.exp (g r a) ≤ b a) (t : ℝ) :
    HasDerivAt (fun r => Real.log (∫ a, Real.exp (g r a) ∂η)) (∫ a, g₁ t a ∂η.tilted (g t)) t ∧
      HasDerivAt (fun r => ∫ a, g₁ r a ∂η.tilted (g r))
        ((∫ a, (g₂ t a + g₁ t a ^ 2) ∂η.tilted (g t)) - (∫ a, g₁ t a ∂η.tilted (g t)) ^ 2) t ∧
      HasDerivAt (fun r => (∫ a, (g₂ r a + g₁ r a ^ 2) ∂η.tilted (g r)) -
          (∫ a, g₁ r a ∂η.tilted (g r)) ^ 2)
        ((∫ a, (g₃ t a + 3 * (g₁ t a * g₂ t a) + g₁ t a ^ 3) ∂η.tilted (g t)) -
          3 * ((∫ a, g₁ t a ∂η.tilted (g t)) * ∫ a, (g₂ t a + g₁ t a ^ 2) ∂η.tilted (g t)) +
          2 * (∫ a, g₁ t a ∂η.tilted (g t)) ^ 3) t := by
  obtain ⟨b, hbi, hbd⟩ := hb t
  have hG0 (a : α) : 0 ≤ G a := (abs_nonneg _).trans (hG₁ 0 a)
  have hG3 (a : α) : 0 ≤ 1 + G a ^ 3 := by have := hG0 a; positivity
  have key {c : ℝ} {r : ℝ} (hr : r ∈ Metric.ball t 1) (a : α) {K : ℝ} (hK : 0 ≤ K)
      (hc : c ≤ K * (1 + G a ^ 3)) : c * Real.exp (g r a) ≤ K * b a :=
    (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hbd r hr a) hK))
  have p1 (a : α) : G a ≤ 1 + G a ^ 3 := by
    nlinarith [hG0 a, sq_nonneg (G a - 1), mul_nonneg (hG0 a) (sq_nonneg (G a - 1))]
  have p2 (a : α) : G a ^ 2 ≤ 1 + G a ^ 3 := by
    nlinarith [hG0 a, sq_nonneg (G a - 1), mul_nonneg (hG0 a) (sq_nonneg (G a - 1))]
  have q (r : ℝ) (a : α) := abs_cumulant_integrands_le (hG₁ r a) (hG₂ r a) (hG₃ r a)
  have b0 (r) (hr : r ∈ Metric.ball t 1) (a : α) : Real.exp (g r a) ≤ b a := by
    simpa using key hr a (c := 1) zero_le_one
      (by linarith [pow_nonneg (hG0 a) 3])
  have b1 (r) (hr : r ∈ Metric.ball t 1) (a : α) : |g₁ r a| * Real.exp (g r a) ≤ b a := by
    simpa using key hr a zero_le_one (by linarith [hG₁ r a, p1 a])
  have d1 := hasDerivAt_integral_tilted_of_forall_exists_envelope hm hm₁ hm₁ hm₂ hg hg₁ hbi b0 b1
    (K := 2) (fun r hr a => key hr a zero_le_two (by linarith [hG₁ r a, p1 a, hG3 a]))
    fun r hr a => key hr a zero_le_two (by
      have := (q r a).1; rw [sq] at this; linarith [p2 a])
  have d2 := hasDerivAt_integral_tilted_of_forall_exists_envelope hm hm₁
    (F := fun r a => g₂ r a + g₁ r a ^ 2) (F₁ := fun r a => g₃ r a + 2 * g₁ r a * g₂ r a)
    (fun r => (hm₂ r).add ((hm₁ r).pow_const 2))
    (fun r => (hm₃ r).add (((hm₁ r).const_mul 2).mul (hm₂ r))) hg
    (fun a r => ((hg₂ a r).add ((hg₁ a r).pow 2)).congr_deriv (by simp)) hbi b0 b1
    (K := 5) (fun r hr a => key hr a (by norm_num) (by linarith [(q r a).1, p2 a, hG3 a]))
    fun r hr a => key hr a (by norm_num) (by
      have := (q r a).2
      rw [show g₃ r a + 2 * g₁ r a * g₂ r a + (g₂ r a + g₁ r a ^ 2) * g₁ r a =
        g₃ r a + 3 * (g₁ r a * g₂ r a) + g₁ r a ^ 3 by ring]
      linarith)
  refine ⟨hasDerivAt_log_integral_exp_of_dominated (Metric.ball_mem_nhds t one_pos)
    (.of_forall fun r => (hm r).exp.aestronglyMeasurable)
    (hbi.mono' (hm t).exp.aestronglyMeasurable (ae_of_all _ fun a => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact b0 t (Metric.mem_ball_self one_pos) a))
    ((hm₁ t).mul (hm t).exp).aestronglyMeasurable hbi
    (ae_of_all _ fun a r hr => by rw [abs_mul, Real.abs_exp]; exact b1 r hr a)
    (ae_of_all _ fun a r _ => hg a r), d1.congr_deriv (by simp only [sq]), ?_⟩
  refine (d2.sub (d1.pow 2)).congr_deriv ?_
  rw [integral_congr_ae (ae_of_all _ fun a => show g₃ t a + 2 * g₁ t a * g₂ t a +
    (g₂ t a + g₁ t a ^ 2) * g₁ t a = g₃ t a + 3 * (g₁ t a * g₂ t a) + g₁ t a ^ 3 by ring),
    integral_congr_ae (ae_of_all _ fun a => show g₂ t a + g₁ t a * g₁ t a =
      g₂ t a + g₁ t a ^ 2 by ring)]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- **Second-order expansion of a log-partition function with an unbounded energy.** The three
derivatives of the energy are at most `G`, `G ^ 2` and `G ^ 3`. If the third moment of `G` under the
Gibbs measure of the parameter `t` is at most `(β (1 + |t|)) ^ 3`, then `y ↦ log ∫ exp (g y a) dη`
is a quadratic polynomial up to an error of at most `52 β ^ 3 |y| ^ 3`, for all `y`. -/
theorem exists_forall_abs_log_integral_exp_sub_quadratic_le_of_moment {g g₁ g₂ g₃ : ℝ → α → ℝ}
    (hm : ∀ t, Measurable (g t)) (hm₁ : ∀ t, Measurable (g₁ t)) (hm₂ : ∀ t, Measurable (g₂ t))
    (hm₃ : ∀ t, Measurable (g₃ t)) (hg : ∀ a t, HasDerivAt (fun r => g r a) (g₁ t a) t)
    (hg₁ : ∀ a t, HasDerivAt (fun r => g₁ r a) (g₂ t a) t)
    (hg₂ : ∀ a t, HasDerivAt (fun r => g₂ r a) (g₃ t a) t) {G : α → ℝ} (hGm : Measurable G)
    (hG₁ : ∀ t a, |g₁ t a| ≤ G a) (hG₂ : ∀ t a, |g₂ t a| ≤ G a ^ 2)
    (hG₃ : ∀ t a, |g₃ t a| ≤ G a ^ 3)
    (hb : ∀ t, ∃ b, Integrable b η ∧
      ∀ r ∈ Metric.ball t 1, ∀ a, (1 + G a ^ 3) * Real.exp (g r a) ≤ b a) {β : ℝ} (hβ : 1 ≤ β)
    (hM : ∀ t, ∫ a, G a ^ 3 ∂η.tilted (g t) ≤ (β * (1 + |t|)) ^ 3) :
    ∃ b c, ∀ y, |Real.log (∫ a, Real.exp (g y a) ∂η) -
      (Real.log (∫ a, Real.exp (g 0 a) ∂η) + y * b + y ^ 2 * c)| ≤ 52 * β ^ 3 * |y| ^ 3 := by
  have hG0 (a : α) : 0 ≤ G a := (abs_nonneg _).trans (hG₁ 0 a)
  have hi (t : ℝ) : Integrable (fun a => Real.exp (g t a)) η ∧
      Integrable (fun a => G a ^ 3 * Real.exp (g t a)) η := by
    obtain ⟨b, hbi, hbd⟩ := hb t
    have h (a : α) := hbd t (Metric.mem_ball_self one_pos) a
    refine ⟨hbi.mono' (hm t).exp.aestronglyMeasurable (ae_of_all _ fun a => ?_),
      hbi.mono' ((hGm.pow_const 3).mul (hm t).exp).aestronglyMeasurable
        (ae_of_all _ fun a => ?_)⟩
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [h a, mul_nonneg (pow_nonneg (hG0 a) 3) (Real.exp_pos (g t a)).le]
    · rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hG0 a) 3) (Real.exp_pos _).le)]
      nlinarith [h a, Real.exp_pos (g t a)]
  have hD (t : ℝ) := hasDerivAt_log_integral_exp_and_cumulants hm hm₁ hm₂ hm₃ hg hg₁ hg₂ hG₁ hG₂
    hG₃ hb t
  have q (r : ℝ) (a : α) := abs_cumulant_integrands_le (hG₁ r a) (hG₂ r a) (hG₃ r a)
  have hR (t : ℝ) : 0 ≤ β * (1 + |t|) := by positivity
  have hmom (t : ℝ) {k : ℕ} (hk : k ≤ 3) {F : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
      (hF : ∀ a, |F a| ≤ c * G a ^ k) :
      |∫ a, F a ∂η.tilted (g t)| ≤ c * (β * (1 + |t|)) ^ k := by
    have hP : IsProbabilityMeasure (η.tilted (g t)) := isProbabilityMeasure_tilted (hi t).1
    exact abs_integral_le_of_integral_pow_le hG0 three_ne_zero hk
      ((integrable_tilted_iff (hi t).1 _).2 (by simpa only [smul_eq_mul, mul_comm] using (hi t).2))
      (hR t) hc (hM t) hF
  have m1 (t : ℝ) := hmom t (k := 1) (by norm_num) zero_le_one
    (F := g₁ t) fun a => by simpa using hG₁ t a
  have m2 (t : ℝ) := hmom t (k := 2) (by norm_num) zero_le_two fun a => (q t a).1
  have m3 (t : ℝ) := hmom t (k := 3) le_rfl (by norm_num) fun a => (q t a).2
  simp only [one_mul, pow_one] at m1
  have hβ2 : β ^ 2 ≤ β ^ 3 := pow_le_pow_right₀ hβ (by norm_num)
  have hr (z a b c y : ℝ) : z - (a + y * b + y ^ 2 * (c / 2)) =
      z - a - (y - 0) • b - ((y - 0) ^ 2 / 2) • c := by simp only [sub_zero, smul_eq_mul]; ring
  refine ⟨_, _, fun y => ((congrArg abs (hr _ _ _ _ y)).trans_le
    (norm_sub_sub_smul_sub_smul_le_of_norm_deriv_le_mul_one_add_abs (x₀ := 0) (x := y)
      (fun t _ => (hD t).1.hasDerivWithinAt) (fun t _ => (hD t).2.1.hasDerivWithinAt)
      (fun t _ => (hD t).2.2.hasDerivWithinAt) (L := 13 * β ^ 3)
      (fun t _ => (m1 t).trans ?_) ?_ fun t _ => ?_)).trans_eq (by rw [sub_zero]; ring)⟩
  · rw [sub_zero]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith
  · have h1 := m1 0
    have h2 := m2 0
    simp only [abs_zero, add_zero, mul_one] at h1 h2
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [← abs_pow] at h3
    refine (abs_sub _ _).trans ((add_le_add h2 h3).trans ?_)
    nlinarith
  · rw [sub_zero]
    refine (abs_third_cumulant_le (m1 t) (m2 t) (m3 t)).trans_eq ?_
    ring

end MeasureTheory
