/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.MeanContinuity

/-!
# Shifts of a Poisson variable

If the mean `r` of a Poisson variable `π` is large, then the laws of `π + k` and `π` are close:
`|𝔼 g (π + k) - 𝔼 g π| ≤ k C / √r` for `|g| ≤ C`. The proof uses the Chen–Stein identity
`r 𝔼 g (π + 1) = 𝔼 π g π` and the bound `𝔼 |π - r| ≤ √r`.

## Main declarations

* `ProbabilityTheory.integral_abs_sub_poissonMeasure_le`: the mean absolute deviation.
* `ProbabilityTheory.integral_abs_sub_integral_prod_poissonMeasure_le`: the mean absolute deviation
  of a Lipschitz function of two independent variables.
* `ProbabilityTheory.norm_integral_poissonMeasure_add_sub_le`: the effect of a shift.
* `ProbabilityTheory.norm_integral_prod_poissonMeasure_add_sub_le`,
  `ProbabilityTheory.abs_integral_prod_poissonMeasure_sub_le`: a shift and a change of the mean for
  two independent variables.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Lemma 4.1 and Remark 4.1.
-/

@[expose] public section

open MeasureTheory Real
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-- The mean absolute deviation of a Poisson variable is at most the standard deviation `√r`. -/
theorem integral_abs_sub_poissonMeasure_le (r : ℝ≥0) :
    ∫ n : ℕ, |(n : ℝ) - r| ∂poissonMeasure r ≤ √r := by
  have h1 := integrable_id_poissonMeasure r
  have h2 := integrable_pow_natCast_poissonMeasure r 2
  have h3 : Integrable (fun n : ℕ => (r : ℝ) ^ 2 - 2 * r * n) (poissonMeasure r) :=
    (integrable_const _).sub (h1.const_mul _)
  have hv : ∫ n : ℕ, ((n : ℝ) - r) ^ 2 ∂poissonMeasure r = r := by
    rw [show (fun n : ℕ => ((n : ℝ) - r) ^ 2) = fun n : ℕ => (n : ℝ) ^ 2 + (r ^ 2 - 2 * r * n) by
      funext n; ring, integral_add h2 h3, integral_sub (integrable_const _) (h1.const_mul _),
      integral_const_mul, integral_id_poissonMeasure, integral_sq_poissonMeasure]
    simp
    ring
  have h4 : Integrable (fun n : ℕ => ((n : ℝ) - r) ^ 2) (poissonMeasure r) :=
    (h2.add h3).congr (ae_of_all _ fun n => by simp only [Pi.add_apply]; ring)
  exact Real.le_sqrt_of_sq_le ((sq_integral_abs_le_integral_sq h4).trans_eq hv)

/-- **The mean absolute deviation of a Lipschitz function of two Poisson variables.** If `g` is
`a`-Lipschitz in the first and `b`-Lipschitz in the second variable, then the mean absolute
deviation of `g` for two independent Poisson variables with the mean `r` is at most
`2 (a + b) √r`. -/
theorem integral_abs_sub_integral_prod_poissonMeasure_le {g : ℕ × ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hg : ∀ p q, |g p - g q| ≤ a * |(p.1 : ℝ) - q.1| + b * |(p.2 : ℝ) - q.2|)
    (r : ℝ≥0) :
    Integrable g ((poissonMeasure r).prod (poissonMeasure r)) ∧
    ∫ p, |g p - ∫ q, g q ∂((poissonMeasure r).prod (poissonMeasure r))|
      ∂((poissonMeasure r).prod (poissonMeasure r)) ≤ 2 * (a + b) * √r := by
  set ρ := (poissonMeasure r).prod (poissonMeasure r)
  have i1 (c : ℝ) : Integrable (fun n : ℕ => |(n : ℝ) - c|) (poissonMeasure r) :=
    ((integrable_id_poissonMeasure r).sub (integrable_const c)).abs
  have i2 (c d : ℝ) : Integrable (fun p : ℕ × ℕ => a * |(p.1 : ℝ) - c| + b * |(p.2 : ℝ) - d|) ρ :=
    (((i1 c).comp_fst _).const_mul a).add (((i1 d).comp_snd _).const_mul b)
  have hgi : Integrable g ρ := by
    have h : Integrable (fun p => g p - g (0, 0)) ρ :=
      (i2 0 0).mono' .of_discrete (ae_of_all _ fun p => by simpa using hg p (0, 0))
    exact (h.add (integrable_const (g (0, 0)))).congr (ae_of_all _ fun p => sub_add_cancel _ _)
  have hD : ∫ p : ℕ × ℕ, (a * |(p.1 : ℝ) - r| + b * |(p.2 : ℝ) - r|) ∂ρ ≤ (a + b) * √r := by
    rw [integral_add (((i1 r).comp_fst _).const_mul a) (((i1 r).comp_snd _).const_mul b),
      integral_const_mul, integral_const_mul,
      integral_fun_fst (f := fun n : ℕ => |(n : ℝ) - r|),
      integral_fun_snd (f := fun n : ℕ => |(n : ℝ) - r|)]
    simp only [probReal_univ, one_smul]
    nlinarith [integral_abs_sub_poissonMeasure_le r]
  refine ⟨hgi, ?_⟩
  set D := ∫ p : ℕ × ℕ, (a * |(p.1 : ℝ) - r| + b * |(p.2 : ℝ) - r|) ∂ρ
  have h (p : ℕ × ℕ) : |g p - ∫ q, g q ∂ρ| ≤ a * |(p.1 : ℝ) - r| + b * |(p.2 : ℝ) - r| + D := by
    have e : g p - ∫ q, g q ∂ρ = ∫ q, (g p - g q) ∂ρ := by
      rw [integral_sub (integrable_const _) hgi]
      simp
    have k : ∫ q : ℕ × ℕ, ((a * |(p.1 : ℝ) - r| + b * |(p.2 : ℝ) - r|) +
        (a * |(q.1 : ℝ) - r| + b * |(q.2 : ℝ) - r|)) ∂ρ =
        a * |(p.1 : ℝ) - r| + b * |(p.2 : ℝ) - r| + D := by
      rw [integral_add (integrable_const _) (i2 r r)]
      simp [D]
    rw [e, ← k, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (g := fun q : ℕ × ℕ => a * |(p.1 : ℝ) - r| +
      b * |(p.2 : ℝ) - r| + (a * |(q.1 : ℝ) - r| + b * |(q.2 : ℝ) - r|))
      ((integrable_const _).add (i2 r r)) (ae_of_all _ fun q => ?_)
    have h1 := abs_sub_le (p.1 : ℝ) r q.1
    have h2 := abs_sub_le (p.2 : ℝ) r q.2
    rw [abs_sub_comm (r : ℝ)] at h1 h2
    refine (hg p q).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  calc _ ≤ ∫ p : ℕ × ℕ, (a * |(p.1 : ℝ) - r| + b * |(p.2 : ℝ) - r| + D) ∂ρ :=
        integral_mono (hgi.sub (integrable_const _)).abs ((i2 r r).add (integrable_const D)) h
    _ = D + D := by
        rw [integral_add (i2 r r) (integrable_const D)]
        simp [D]
    _ ≤ 2 * (a + b) * √r := by linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A Poisson average changes little if the variable is shifted by one:**
`‖∫ g (n + 1) dPo(r) - ∫ g n dPo(r)‖ ≤ C / √r` for `‖g‖ ≤ C`. By the Chen–Stein identity
`r ∫ g (n + 1) dPo(r) = ∫ n g n dPo(r)`, the difference is the average of `(n / r - 1) g n`. -/
theorem norm_integral_poissonMeasure_succ_sub_le [CompleteSpace E] {g : ℕ → E} {C : ℝ}
    (hg : ∀ n, ‖g n‖ ≤ C) {r : ℝ≥0} (hr : r ≠ 0) :
    ‖∫ n, g (n + 1) ∂poissonMeasure r - ∫ n, g n ∂poissonMeasure r‖ ≤ C / √r := by
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hr)
  have hi : ∀ k, Integrable (fun n => g (n + k)) (poissonMeasure r) := fun k =>
    .of_bound .of_discrete C (ae_of_all _ fun n => hg _)
  have hr0 : Integrable g (poissonMeasure r) := hi 0
  have e : (r : ℝ) • (∫ n, g (n + 1) ∂poissonMeasure r - ∫ n, g n ∂poissonMeasure r) =
      ∫ n : ℕ, ((n : ℝ) - r) • g n ∂poissonMeasure r := by
    simp_rw [sub_smul]
    rw [smul_sub, ← integral_smul_poissonMeasure (hi 1), integral_sub
      (integrable_smul_poissonMeasure (hi 1)) (by exact hr0.smul (r : ℝ)), integral_smul]
  have hd : Integrable (fun n : ℕ => |(n : ℝ) - r| * C) (poissonMeasure r) :=
    (((integrable_id_poissonMeasure r).sub (integrable_const _)).abs).mul_const C
  have hn : ∀ n : ℕ, ‖((n : ℝ) - r) • g n‖ ≤ |(n : ℝ) - r| * C := fun n => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hg n) (abs_nonneg _)
  have h := (norm_integral_le_of_norm_le hd (ae_of_all _ hn)).trans_eq (integral_mul_const _ _)
  rw [← e, norm_smul, Real.norm_of_nonneg hr'.le] at h
  rw [le_div_iff₀ (Real.sqrt_pos.2 hr')]
  refine le_of_mul_le_mul_left ?_ (Real.sqrt_pos.2 hr')
  calc √r * (‖∫ n, g (n + 1) ∂poissonMeasure r - ∫ n, g n ∂poissonMeasure r‖ * √r)
      = r * ‖∫ n, g (n + 1) ∂poissonMeasure r - ∫ n, g n ∂poissonMeasure r‖ := by
        rw [mul_left_comm, Real.mul_self_sqrt hr'.le, mul_comm]
    _ ≤ √r * C := h.trans (mul_le_mul_of_nonneg_right (integral_abs_sub_poissonMeasure_le r)
        ((norm_nonneg _).trans (hg 0)))

/-- The shift of a Poisson variable by `k` changes the average of `‖g‖ ≤ C` by at most
`k C / √r`. -/
theorem norm_integral_poissonMeasure_add_sub_le [CompleteSpace E] {g : ℕ → E} {C : ℝ}
    (hg : ∀ n, ‖g n‖ ≤ C) {r : ℝ≥0} (hr : r ≠ 0) (k : ℕ) :
    ‖∫ n, g (n + k) ∂poissonMeasure r - ∫ n, g n ∂poissonMeasure r‖ ≤ k * (C / √r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := norm_integral_poissonMeasure_succ_sub_le (g := fun n => g (n + k)) (fun n => hg _) hr
    simp only [add_right_comm _ 1 k] at h
    simp only [← add_assoc]
    push_cast
    rw [add_one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_comm _ (C / √r) ▸ add_le_add h ih)

/-- **Shifts of two independent Poisson variables** (Panchenko, Lemma 4.1). If `‖g‖ ≤ C`, then
the average of `g` changes by at most `(k + l) C / √r` when the two independent variables with the
mean `r` are shifted by `k` and `l`. -/
theorem norm_integral_prod_poissonMeasure_add_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℕ → ℕ → E} {C : ℝ} (hg : ∀ m n, ‖g m n‖ ≤ C) {r : ℝ≥0}
    (hr : r ≠ 0) (k l : ℕ) :
    ‖∫ p, g (p.1 + k) (p.2 + l) ∂((poissonMeasure r).prod (poissonMeasure r)) -
      ∫ p, g p.1 p.2 ∂((poissonMeasure r).prod (poissonMeasure r))‖ ≤ (k + l) * (C / √r) := by
  have hi : ∀ f : ℕ × ℕ → E, (∀ p, ‖f p‖ ≤ C) →
      Integrable f ((poissonMeasure r).prod (poissonMeasure r)) := fun f hf =>
    .of_bound .of_discrete C (ae_of_all _ hf)
  have hb : ∀ f : ℕ → E, (∀ n, ‖f n‖ ≤ C) → ‖∫ n, f n ∂poissonMeasure r‖ ≤ C := fun f hf => by
    simpa using norm_integral_le_of_norm_le_const (ae_of_all (poissonMeasure r) hf)
  have h1 := norm_integral_poissonMeasure_add_sub_le
    (g := fun m => ∫ n, g m (n + l) ∂poissonMeasure r) (fun m => hb _ fun n => hg _ _) hr k
  have h2 := norm_integral_poissonMeasure_add_sub_le
    (g := fun n => ∫ m, g m n ∂poissonMeasure r) (fun m => hb _ fun n => hg _ _) hr l
  rw [← integral_prod (fun p : ℕ × ℕ => g (p.1 + k) (p.2 + l)) (hi _ fun p => hg _ _),
    ← integral_prod (fun p : ℕ × ℕ => g p.1 (p.2 + l)) (hi _ fun p => hg _ _)] at h1
  rw [← integral_prod_symm (fun p : ℕ × ℕ => g p.1 (p.2 + l)) (hi _ fun p => hg _ _),
    ← integral_prod_symm (fun p : ℕ × ℕ => g p.1 p.2) (hi _ fun p => hg _ _)] at h2
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)

/-- **Two independent Poisson variables with a different mean** (Panchenko, Remark 4.1). If
`|g| ≤ C`, then the average of `g` over two independent Poisson variables with the same mean is
`4 C`-Lipschitz in the mean. -/
theorem abs_integral_prod_poissonMeasure_sub_le {g : ℕ → ℕ → ℝ} {C : ℝ} (hg : ∀ m n, |g m n| ≤ C)
    (a b : ℝ≥0) :
    |∫ p, g p.1 p.2 ∂((poissonMeasure a).prod (poissonMeasure a)) -
      ∫ p, g p.1 p.2 ∂((poissonMeasure b).prod (poissonMeasure b))| ≤ 4 * C * |(a : ℝ) - b| := by
  have hi : ∀ a b, Integrable (fun p : ℕ × ℕ => g p.1 p.2)
      ((poissonMeasure a).prod (poissonMeasure b)) := fun a b =>
    .of_bound .of_discrete C (ae_of_all _ fun p => hg _ _)
  have hb : ∀ r (f : ℕ → ℝ), (∀ n, |f n| ≤ C) → |∫ n, f n ∂poissonMeasure r| ≤ C := fun r f hf => by
    simpa using norm_integral_le_of_norm_le_const (f := f) (ae_of_all (poissonMeasure r) hf)
  have h1 := abs_integral_poissonMeasure_sub_le (fun m => ∫ n, g m n ∂poissonMeasure a)
    (fun m => hb _ _ fun n => hg _ _) a b
  have h2 := abs_integral_poissonMeasure_sub_le (fun n => ∫ m, g m n ∂poissonMeasure b)
    (fun m => hb _ _ fun n => hg _ _) a b
  rw [← integral_prod (fun p : ℕ × ℕ => g p.1 p.2) (hi _ _),
    ← integral_prod (fun p : ℕ × ℕ => g p.1 p.2) (hi _ _)] at h1
  rw [← integral_prod_symm (fun p : ℕ × ℕ => g p.1 p.2) (hi _ _),
    ← integral_prod_symm (fun p : ℕ × ℕ => g p.1 p.2) (hi _ _)] at h2
  linarith [abs_sub_le (∫ p, g p.1 p.2 ∂((poissonMeasure a).prod (poissonMeasure a)))
    (∫ p, g p.1 p.2 ∂((poissonMeasure b).prod (poissonMeasure a)))
    (∫ p, g p.1 p.2 ∂((poissonMeasure b).prod (poissonMeasure b)))]

/-- If two bounded functions of two independent Poisson variables with the mean `r` differ by at
most `a + i b₁ + j b₂` at `(i, j)`, then their averages differ by at most `a + r (b₁ + b₂)`. -/
theorem abs_integral_prod_poissonMeasure_sub_le_of_affine_bound {f g : ℕ → ℕ → ℝ} {C a b₁ b₂ : ℝ}
    (hf : ∀ m n, |f m n| ≤ C) (hg : ∀ m n, |g m n| ≤ C)
    (h : ∀ m n, |f m n - g m n| ≤ a + m * b₁ + n * b₂) (r : ℝ≥0) :
    |∫ p, f p.1 p.2 ∂((poissonMeasure r).prod (poissonMeasure r)) -
      ∫ p, g p.1 p.2 ∂((poissonMeasure r).prod (poissonMeasure r))| ≤ a + r * (b₁ + b₂) := by
  have hi : ∀ f : ℕ → ℕ → ℝ, (∀ m n, |f m n| ≤ C) → Integrable (fun p : ℕ × ℕ => f p.1 p.2)
      ((poissonMeasure r).prod (poissonMeasure r)) := fun f hf =>
    .of_bound .of_discrete C (ae_of_all _ fun p => hf _ _)
  have hn := integrable_id_poissonMeasure r
  have h1 : Integrable (fun p : ℕ × ℕ => (p.1 : ℝ) * b₁) ((poissonMeasure r).prod
      (poissonMeasure r)) := (hn.mul_const b₁).comp_fst _
  have h2 : Integrable (fun p : ℕ × ℕ => (p.2 : ℝ) * b₂) ((poissonMeasure r).prod
      (poissonMeasure r)) := (hn.mul_const b₂).comp_snd _
  rw [← integral_sub (hi f hf) (hi g hg)]
  refine (norm_integral_le_of_norm_le (f := fun p : ℕ × ℕ => f p.1 p.2 - g p.1 p.2)
    (((integrable_const a).add h1).add h2) (ae_of_all _ fun p => h p.1 p.2)).trans_eq ?_
  have e1 := integral_fun_fst (μ := poissonMeasure r) (ν := poissonMeasure r)
    (fun n : ℕ => (n : ℝ) * b₁)
  have e2 := integral_fun_snd (μ := poissonMeasure r) (ν := poissonMeasure r)
    (fun n : ℕ => (n : ℝ) * b₂)
  rw [integral_add' ((integrable_const a).add h1) h2, integral_add' (integrable_const a) h1, e1, e2,
    integral_mul_const, integral_mul_const, integral_id_poissonMeasure]
  simp
  ring

end ProbabilityTheory
