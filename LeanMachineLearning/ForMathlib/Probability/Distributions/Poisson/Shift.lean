/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LipschitzIntegrable
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.MeanContinuity
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.ParameterDerivative
public import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
public import LeanMachineLearning.ForMathlib.Probability.Moments.Variance

/-!
# Shifts of a Poisson variable

If the mean `r` of a Poisson variable `π` is large, then the laws of `π + k` and `π` are close:
`|𝔼 g (π + k) - 𝔼 g π| ≤ k C / √r` for `|g| ≤ C`. The proof uses the Chen–Stein identity
`r 𝔼 g (π + 1) = 𝔼 π g π` and the bound `𝔼 |π - r| ≤ √r`.

## Main declarations

* `ProbabilityTheory.integral_abs_sub_poissonMeasure_le`: the mean absolute deviation.
* `ProbabilityTheory.integral_norm_sub_integral_prod_poissonMeasure_le`: the mean absolute deviation
  of a Lipschitz function of two independent variables.
* `ProbabilityTheory.norm_integral_poissonMeasure_add_sub_le`: the effect of a shift.
* `lipschitzWith_of_dist_succ_le`, `lipschitzWith_of_norm_succ_sub_le`,
  `ProbabilityTheory.norm_integral_poissonMeasure_sub_le_of_norm_succ_sub_le`: a Poisson number of
  steps against a fixed number `m`, for a sequence with bounded increments.
* `ProbabilityTheory.integrable_poissonMeasure_of_norm_succ_sub_le`,
  `norm_integral_poissonMeasure_sub_integral_poissonMeasure_le_of_norm_succ_sub_le`,
  `ProbabilityTheory.hasDerivAt_integral_poissonMeasure_of_norm_succ_sub_le`: such a sequence is
  integrable for every Poisson law, its mean is `C`-Lipschitz in the Poisson parameter, and its
  mean is differentiable in the parameter.
* `ProbabilityTheory.variance_poissonMeasure_le_of_abs_succ_sub_le`: its variance at a Poisson
  variable of mean `r` is at most `C² r`.
* `ProbabilityTheory.variance_prod_poissonMeasure_le`: the variance at a Poisson number of steps,
  from the variances at fixed numbers of steps and the increments of the means.
* `ProbabilityTheory.variance_le_mul_variance_natCast_of_abs_succ_sub_le`,
  `ProbabilityTheory.variance_prod_le_of_abs_succ_sub_le`: the same two bounds for any law of the
  number of steps with a finite second moment.
* `ProbabilityTheory.norm_integral_prod_poissonMeasure_add_sub_le`,
  `ProbabilityTheory.norm_integral_prod_poissonMeasure_sub_le`: a shift and a change of the means
  for two independent variables.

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
  simpa only [TauCeti.Probability.integral_natCast_poissonMeasure,
    TauCeti.Probability.variance_natCast_poissonMeasure] using
    TauCeti.integral_abs_sub_integral_le_sqrt_variance (memLp_natCast_poissonMeasure r)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The mean absolute deviation of a Lipschitz function of two Poisson variables.** If `g` is
`a`-Lipschitz in the first and `b`-Lipschitz in the second variable, then the mean absolute
deviation of `g` for two independent Poisson variables with the means `r` and `s` is at most
`2 (a √r + b √s)`. -/
theorem integral_norm_sub_integral_prod_poissonMeasure_le [CompleteSpace E] {g : ℕ × ℕ → E}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : ∀ p q, ‖g p - g q‖ ≤ a * |(p.1 : ℝ) - q.1| + b * |(p.2 : ℝ) - q.2|)
    (r s : ℝ≥0) :
    Integrable g ((poissonMeasure r).prod (poissonMeasure s)) ∧
    ∫ p, ‖g p - ∫ q, g q ∂((poissonMeasure r).prod (poissonMeasure s))‖
      ∂((poissonMeasure r).prod (poissonMeasure s)) ≤ 2 * (a * √r + b * √s) := by
  set ρ := (poissonMeasure r).prod (poissonMeasure s)
  have i1 (t : ℝ≥0) (c : ℝ) : Integrable (fun n : ℕ => |(n : ℝ) - c|) (poissonMeasure t) :=
    ((integrable_natCast_poissonMeasure t).sub (integrable_const c)).abs
  have i2 (c d : ℝ) : Integrable (fun p : ℕ × ℕ => a * |(p.1 : ℝ) - c| + b * |(p.2 : ℝ) - d|) ρ :=
    (((i1 r c).comp_fst _).const_mul a).add (((i1 s d).comp_snd _).const_mul b)
  have hgi : Integrable g ρ := by
    have h : Integrable (fun p => g p - g (0, 0)) ρ :=
      (i2 0 0).mono' .of_discrete (ae_of_all _ fun p => by simpa using hg p (0, 0))
    exact (h.add (integrable_const (g (0, 0)))).congr (ae_of_all _ fun p => sub_add_cancel _ _)
  have hD : ∫ p : ℕ × ℕ, (a * |(p.1 : ℝ) - r| + b * |(p.2 : ℝ) - s|) ∂ρ ≤ a * √r + b * √s := by
    rw [integral_add (((i1 r r).comp_fst _).const_mul a) (((i1 s s).comp_snd _).const_mul b),
      integral_const_mul, integral_const_mul,
      integral_fun_fst (f := fun n : ℕ => |(n : ℝ) - r|),
      integral_fun_snd (f := fun n : ℕ => |(n : ℝ) - s|)]
    simp only [probReal_univ, one_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (integral_abs_sub_poissonMeasure_le r) ha)
      (mul_le_mul_of_nonneg_left (integral_abs_sub_poissonMeasure_le s) hb)
  refine ⟨hgi, ?_⟩
  set D := ∫ p : ℕ × ℕ, (a * |(p.1 : ℝ) - r| + b * |(p.2 : ℝ) - s|) ∂ρ
  have h (p : ℕ × ℕ) : ‖g p - ∫ q, g q ∂ρ‖ ≤ a * |(p.1 : ℝ) - r| + b * |(p.2 : ℝ) - s| + D := by
    have e : g p - ∫ q, g q ∂ρ = ∫ q, (g p - g q) ∂ρ := by
      rw [integral_sub (integrable_const _) hgi]
      simp
    have k : ∫ q : ℕ × ℕ, ((a * |(p.1 : ℝ) - r| + b * |(p.2 : ℝ) - s|) +
        (a * |(q.1 : ℝ) - r| + b * |(q.2 : ℝ) - s|)) ∂ρ =
        a * |(p.1 : ℝ) - r| + b * |(p.2 : ℝ) - s| + D := by
      rw [integral_add (integrable_const _) (i2 r s)]
      simp [D]
    rw [e, ← k]
    refine norm_integral_le_of_norm_le ((integrable_const _).add (i2 r s)) (ae_of_all _ fun q => ?_)
    have h1 := abs_sub_le (p.1 : ℝ) r q.1
    have h2 := abs_sub_le (p.2 : ℝ) s q.2
    rw [abs_sub_comm (r : ℝ)] at h1
    rw [abs_sub_comm (s : ℝ)] at h2
    refine (hg p q).trans ?_
    linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  calc _ ≤ ∫ p : ℕ × ℕ, (a * |(p.1 : ℝ) - r| + b * |(p.2 : ℝ) - s| + D) ∂ρ :=
        integral_mono (hgi.sub (integrable_const _)).norm ((i2 r s).add (integrable_const D)) h
    _ = D + D := by
        rw [integral_add (i2 r s) (integrable_const D)]
        simp [D]
    _ ≤ 2 * (a * √r + b * √s) := by linarith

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
    (((integrable_natCast_poissonMeasure r).sub (integrable_const _)).abs).mul_const C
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

/-- **Shifts of two independent Poisson variables** (Panchenko, Lemma 4.1, for equal means). If
`‖g‖ ≤ C`, then the average of `g` changes by at most `k C / √r + l C / √s` when the two independent
variables with the means `r` and `s` are shifted by `k` and `l`. -/
theorem norm_integral_prod_poissonMeasure_add_sub_le [CompleteSpace E] {g : ℕ → ℕ → E} {C : ℝ}
    (hg : ∀ m n, ‖g m n‖ ≤ C) {r s : ℝ≥0} (hr : r ≠ 0) (hs : s ≠ 0) (k l : ℕ) :
    ‖∫ p, g (p.1 + k) (p.2 + l) ∂((poissonMeasure r).prod (poissonMeasure s)) -
      ∫ p, g p.1 p.2 ∂((poissonMeasure r).prod (poissonMeasure s))‖ ≤
        k * (C / √r) + l * (C / √s) := by
  have hi : ∀ f : ℕ × ℕ → E, (∀ p, ‖f p‖ ≤ C) →
      Integrable f ((poissonMeasure r).prod (poissonMeasure s)) := fun f hf =>
    .of_bound .of_discrete C (ae_of_all _ hf)
  have hb : ∀ (t : ℝ≥0) (f : ℕ → E), (∀ n, ‖f n‖ ≤ C) → ‖∫ n, f n ∂poissonMeasure t‖ ≤ C :=
    fun t f hf => by
      simpa using norm_integral_le_of_norm_le_const (ae_of_all (poissonMeasure t) hf)
  have h1 := norm_integral_poissonMeasure_add_sub_le
    (g := fun m => ∫ n, g m (n + l) ∂poissonMeasure s) (fun m => hb _ _ fun n => hg _ _) hr k
  have h2 := norm_integral_poissonMeasure_add_sub_le
    (g := fun n => ∫ m, g m n ∂poissonMeasure r) (fun m => hb _ _ fun n => hg _ _) hs l
  rw [← integral_prod (fun p : ℕ × ℕ => g (p.1 + k) (p.2 + l)) (hi _ fun p => hg _ _),
    ← integral_prod (fun p : ℕ × ℕ => g p.1 (p.2 + l)) (hi _ fun p => hg _ _)] at h1
  rw [← integral_prod_symm (fun p : ℕ × ℕ => g p.1 (p.2 + l)) (hi _ fun p => hg _ _),
    ← integral_prod_symm (fun p : ℕ × ℕ => g p.1 p.2) (hi _ fun p => hg _ _)] at h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)

/-- **Two independent Poisson variables with different means** (Panchenko, Remark 4.1, for equal
means). If `‖g‖ ≤ C`, then the average of `g` over two independent Poisson variables is
`2 C`-Lipschitz in each of the two means. -/
theorem norm_integral_prod_poissonMeasure_sub_le {g : ℕ → ℕ → E} {C : ℝ} (hg : ∀ m n, ‖g m n‖ ≤ C)
    (a a' b b' : ℝ≥0) :
    ‖∫ p, g p.1 p.2 ∂((poissonMeasure a).prod (poissonMeasure a')) -
      ∫ p, g p.1 p.2 ∂((poissonMeasure b).prod (poissonMeasure b'))‖ ≤
        2 * C * (|(a : ℝ) - b| + |(a' : ℝ) - b'|) := by
  have hi : ∀ a b, Integrable (fun p : ℕ × ℕ => g p.1 p.2)
      ((poissonMeasure a).prod (poissonMeasure b)) := fun a b =>
    .of_bound .of_discrete C (ae_of_all _ fun p => hg _ _)
  have hb : ∀ r (f : ℕ → E), (∀ n, ‖f n‖ ≤ C) → ‖∫ n, f n ∂poissonMeasure r‖ ≤ C := fun r f hf => by
    simpa using norm_integral_le_of_norm_le_const (f := f) (ae_of_all (poissonMeasure r) hf)
  have h1 := norm_integral_poissonMeasure_sub_le (fun m => ∫ n, g m n ∂poissonMeasure a')
    (fun m => hb _ _ fun n => hg _ _) a b
  have h2 := norm_integral_poissonMeasure_sub_le (fun n => ∫ m, g m n ∂poissonMeasure b)
    (fun m => hb _ _ fun n => hg _ _) a' b'
  rw [← integral_prod (fun p : ℕ × ℕ => g p.1 p.2) (hi _ _),
    ← integral_prod (fun p : ℕ × ℕ => g p.1 p.2) (hi _ _)] at h1
  rw [← integral_prod_symm (fun p : ℕ × ℕ => g p.1 p.2) (hi _ _),
    ← integral_prod_symm (fun p : ℕ × ℕ => g p.1 p.2) (hi _ _)] at h2
  rw [mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)

/-- If two bounded functions of two independent Poisson variables with the means `r` and `s` differ
by at most `a + i b₁ + j b₂` at `(i, j)`, then their averages differ by at most
`a + r b₁ + s b₂`. -/
theorem norm_integral_prod_poissonMeasure_sub_le_of_affine_bound {f g : ℕ → ℕ → E} {C a b₁ b₂ : ℝ}
    (hf : ∀ m n, ‖f m n‖ ≤ C) (hg : ∀ m n, ‖g m n‖ ≤ C)
    (h : ∀ m n, ‖f m n - g m n‖ ≤ a + m * b₁ + n * b₂) (r s : ℝ≥0) :
    ‖∫ p, f p.1 p.2 ∂((poissonMeasure r).prod (poissonMeasure s)) -
      ∫ p, g p.1 p.2 ∂((poissonMeasure r).prod (poissonMeasure s))‖ ≤ a + r * b₁ + s * b₂ := by
  have hi : ∀ f : ℕ → ℕ → E, (∀ m n, ‖f m n‖ ≤ C) → Integrable (fun p : ℕ × ℕ => f p.1 p.2)
      ((poissonMeasure r).prod (poissonMeasure s)) := fun f hf =>
    .of_bound .of_discrete C (ae_of_all _ fun p => hf _ _)
  have h1 : Integrable (fun p : ℕ × ℕ => (p.1 : ℝ) * b₁) ((poissonMeasure r).prod
      (poissonMeasure s)) := ((integrable_natCast_poissonMeasure r).mul_const b₁).comp_fst _
  have h2 : Integrable (fun p : ℕ × ℕ => (p.2 : ℝ) * b₂) ((poissonMeasure r).prod
      (poissonMeasure s)) := ((integrable_natCast_poissonMeasure s).mul_const b₂).comp_snd _
  rw [← integral_sub (hi f hf) (hi g hg)]
  refine (norm_integral_le_of_norm_le (f := fun p : ℕ × ℕ => f p.1 p.2 - g p.1 p.2)
    (((integrable_const a).add h1).add h2) (ae_of_all _ fun p => h p.1 p.2)).trans_eq ?_
  have e1 := integral_fun_fst (μ := poissonMeasure r) (ν := poissonMeasure s)
    (fun n : ℕ => (n : ℝ) * b₁)
  have e2 := integral_fun_snd (μ := poissonMeasure r) (ν := poissonMeasure s)
    (fun n : ℕ => (n : ℝ) * b₂)
  rw [integral_add' ((integrable_const a).add h1) h2, integral_add' (integrable_const a) h1, e1, e2,
    integral_mul_const, integral_mul_const, TauCeti.Probability.integral_natCast_poissonMeasure,
    TauCeti.Probability.integral_natCast_poissonMeasure]
  simp

end ProbabilityTheory

/-- **Bounded steps give a Lipschitz sequence:** if consecutive terms of `f : ℕ → α` are at
distance at most `C`, then `f` is `C`-Lipschitz. -/
theorem lipschitzWith_of_dist_succ_le {α : Type*} [PseudoMetricSpace α] {f : ℕ → α} {C : ℝ≥0}
    (hf : ∀ n, dist (f n) (f (n + 1)) ≤ C) : LipschitzWith C f := by
  have h : ∀ {a b : ℕ}, a ≤ b → dist (f a) (f b) ≤ C * dist a b := fun {a b} hab => by
    have := dist_le_Ico_sum_of_dist_le (f := f) hab (d := fun _ => C) fun {k} _ _ => hf k
    rwa [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm, Nat.cast_sub hab, ← abs_of_nonneg
      (sub_nonneg.2 (Nat.cast_le.2 hab) : (0 : ℝ) ≤ b - a), abs_sub_comm, ← Nat.dist_eq] at this
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rcases le_total a b with hab | hba
  · exact h hab
  · rw [dist_comm, dist_comm a]; exact h hba

/-- **Bounded increments give a Lipschitz sequence** in a seminormed group. -/
theorem lipschitzWith_of_norm_succ_sub_le {E : Type*} [SeminormedAddCommGroup E] {g : ℕ → E}
    {C : ℝ≥0} (hg : ∀ n, ‖g (n + 1) - g n‖ ≤ C) : LipschitzWith C g :=
  lipschitzWith_of_dist_succ_le fun n => by rw [dist_comm, dist_eq_norm]; exact hg n

/-- **Telescoping bound**: if consecutive terms of `g : ℕ → E` differ by at most `C`, then
`‖g n - g 0‖ ≤ C n`. -/
theorem norm_sub_zero_le_of_norm_succ_sub_le {E : Type*} [SeminormedAddCommGroup E]
    {g : ℕ → E} {C : ℝ≥0} (hg : ∀ n, ‖g (n + 1) - g n‖ ≤ C) (n : ℕ) :
    ‖g n - g 0‖ ≤ C * n := by
  have h := (lipschitzWith_of_norm_succ_sub_le hg).dist_le_mul n 0
  have hd : dist n 0 = (n : ℝ) := by simp [Nat.dist_eq]
  rwa [dist_eq_norm, hd] at h

/-- The real form of `norm_sub_zero_le_of_norm_succ_sub_le`, with a real constant. -/
theorem abs_sub_zero_le_of_abs_succ_sub_le {g : ℕ → ℝ} {C : ℝ}
    (hg : ∀ n, |g (n + 1) - g n| ≤ C) (n : ℕ) : |g n - g 0| ≤ C * n := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hg 0)
  have h := norm_sub_zero_le_of_norm_succ_sub_le (C := C.toNNReal) (g := g) (fun n => by
    rw [Real.coe_toNNReal C hC, Real.norm_eq_abs]; exact hg n) n
  rwa [Real.coe_toNNReal C hC, Real.norm_eq_abs] at h

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A Poisson number of terms against a fixed number.** If `g` has increments of norm at most
`C`, then the mean of `g` at a Poisson variable with mean `r` is within `C (√r + |r - m|)` of
`g m`: the variable is within `√r` of its mean on average. -/
theorem norm_integral_poissonMeasure_sub_le_of_norm_succ_sub_le [CompleteSpace E] {g : ℕ → E}
    {C : ℝ≥0} (hg : ∀ n, ‖g (n + 1) - g n‖ ≤ C) (r : ℝ≥0) (m : ℕ) :
    ‖∫ n, g n ∂poissonMeasure r - g m‖ ≤ C * (√r + |(r : ℝ) - m|) := by
  have hr : Integrable (fun n : ℕ => |(n : ℝ) - r|) (poissonMeasure r) :=
    ((integrable_natCast_poissonMeasure r).sub (integrable_const (r : ℝ))).abs
  have hd : Integrable (fun n : ℕ => dist n m) (poissonMeasure r) := by
    simpa only [Nat.dist_eq, Pi.sub_apply] using
      ((integrable_natCast_poissonMeasure r).sub (integrable_const (m : ℝ))).abs
  refine ((lipschitzWith_of_norm_succ_sub_le hg).norm_integral_sub_le_integral_dist
    .of_discrete m hd).trans (mul_le_mul_of_nonneg_left ?_ C.val_nonneg)
  calc ∫ n, dist n m ∂poissonMeasure r ≤ ∫ n, (|(n : ℝ) - r| + |(r : ℝ) - m|) ∂poissonMeasure r :=
        integral_mono hd (hr.add (integrable_const _)) fun n => by
          simpa only [Nat.dist_eq] using abs_sub_le (n : ℝ) r m
    _ ≤ √r + |(r : ℝ) - m| := by
        rw [integral_add hr (integrable_const _), integral_const, probReal_univ, one_smul]
        exact add_le_add_left (integral_abs_sub_poissonMeasure_le r) _

omit [NormedSpace ℝ E] in
/-- A sequence with increments of norm at most `C` is integrable for every Poisson law: its norm
grows at most linearly. -/
theorem integrable_poissonMeasure_of_norm_succ_sub_le {g : ℕ → E} {C : ℝ≥0}
    (hg : ∀ n, ‖g (n + 1) - g n‖ ≤ C) (r : ℝ≥0) : Integrable g (poissonMeasure r) :=
  (lipschitzWith_of_norm_succ_sub_le hg).integrable_of_integrable_dist .of_discrete 0
    (by simpa only [Nat.dist_eq, Nat.cast_zero, sub_zero] using
      (integrable_natCast_poissonMeasure r).abs)

/-- **Poisson averages of a sequence with bounded increments are Lipschitz in the mean:**
if `‖g (n + 1) - g n‖ ≤ C` for all `n`, then
`‖∫ n, g n ∂Po(a) - ∫ n, g n ∂Po(b)‖ ≤ C * |a - b|`. -/
theorem norm_integral_poissonMeasure_sub_integral_poissonMeasure_le_of_norm_succ_sub_le
    {g : ℕ → E} {C : ℝ≥0} (hg : ∀ n, ‖g (n + 1) - g n‖ ≤ C) (a b : ℝ≥0) :
    ‖∫ n, g n ∂poissonMeasure a - ∫ n, g n ∂poissonMeasure b‖ ≤ C * |(a : ℝ) - b| := by
  have hstep : ∀ (x d : ℝ≥0),
      ‖∫ n, g n ∂poissonMeasure (x + d) - ∫ n, g n ∂poissonMeasure x‖ ≤ C * (d : ℝ) := fun x d =>
    (norm_integral_poissonMeasure_add_mean_sub_le_of_bound g
      (integrable_poissonMeasure_of_norm_succ_sub_le hg x)
      (integrable_poissonMeasure_of_norm_succ_sub_le hg (x + d))
      ((integrable_natCast_poissonMeasure d).const_mul (C : ℝ))
      fun m k => by
        have := (lipschitzWith_of_norm_succ_sub_le hg).dist_le_mul (m + k) m
        rw [dist_eq_norm, Nat.dist_eq] at this
        simpa [Nat.cast_add] using this).trans_eq <| by
      rw [integral_const_mul, TauCeti.Probability.integral_natCast_poissonMeasure]
  rcases le_total a b with hab | hab
  · obtain ⟨d, rfl⟩ := le_iff_exists_add.1 hab
    rw [norm_sub_rev, abs_sub_comm (a : ℝ)]
    simpa using hstep a d
  · obtain ⟨d, rfl⟩ := le_iff_exists_add.1 hab
    simpa using hstep b d

/-- **The derivative in the mean of a Poisson variable** for a sequence with bounded increments:
`d/dt 𝔼 g (π_t) = 𝔼 (g (π_t + 1) - g π_t)` for every `t > 0`. -/
theorem hasDerivAt_integral_poissonMeasure_of_norm_succ_sub_le [CompleteSpace E]
    [FiniteDimensional ℝ E] {g : ℕ → E} {C : ℝ≥0} (hg : ∀ n, ‖g (n + 1) - g n‖ ≤ C) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => ∫ n, g n ∂poissonMeasure s.toNNReal)
      (∫ n, (g (n + 1) - g n) ∂poissonMeasure t.toNNReal) t :=
  hasDerivAt_integral_poissonMeasure g ht (r := (t + 1).toNNReal)
    (by rw [Real.coe_toNNReal _ (by linarith)]; linarith)
    (integrable_poissonMeasure_of_norm_succ_sub_le hg _)

/-- **The variance of a sequence with bounded increments at a random number of steps:**
`Var g(π) ≤ C² Var π` for `|g (n + 1) - g n| ≤ C` and any law of `π` on `ℕ` with a finite second
moment. -/
theorem variance_le_mul_variance_natCast_of_abs_succ_sub_le {ρ : Measure ℕ}
    [IsProbabilityMeasure ρ] (hρ : MemLp (fun n : ℕ => (n : ℝ)) 2 ρ) {g : ℕ → ℝ} {C : ℝ≥0}
    (hg : ∀ n, |g (n + 1) - g n| ≤ C) : Var[g; ρ] ≤ C ^ 2 * Var[fun n : ℕ => (n : ℝ); ρ] := by
  have hL := lipschitzWith_of_norm_succ_sub_le (g := g) fun n => (Real.norm_eq_abs _).trans_le
    (hg n)
  have h := evariance_le_mul_evariance_of_abs_sub_le (μ := ρ) (f := g)
    (h := fun n : ℕ => (n : ℝ)) .of_discrete .of_discrete (K := C) fun x y => by
      simpa only [Real.dist_eq, Nat.dist_eq] using hL.dist_le_mul x y
  calc Var[g; ρ] ≤ ((C : ℝ≥0∞) ^ 2 * evariance (fun n : ℕ => (n : ℝ)) ρ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hρ.evariance_ne_top) h
    _ = C ^ 2 * Var[fun n : ℕ => (n : ℝ); ρ] := by
        rw [ENNReal.toReal_mul, ← variance]
        simp

/-- **The variance of a sequence with bounded increments at a Poisson variable:**
`Var g(π) ≤ C² r` for `π ~ Po(r)` and `|g (n + 1) - g n| ≤ C`. -/
theorem variance_poissonMeasure_le_of_abs_succ_sub_le {g : ℕ → ℝ} {C : ℝ≥0}
    (hg : ∀ n, |g (n + 1) - g n| ≤ C) (r : ℝ≥0) : Var[g; poissonMeasure r] ≤ C ^ 2 * r := by
  simpa only [TauCeti.Probability.variance_natCast_poissonMeasure] using
    variance_le_mul_variance_natCast_of_abs_succ_sub_le (memLp_natCast_poissonMeasure r) hg

/-- **The variance at a random number of steps.** Let `π` be a random number of steps with a
finite second moment, independent of the rest of the randomness, and let `F (n, ω)` be square
integrable. If the variance of `F (n, ·)` is at most `A + B n` and its mean changes by at most `C`
from `n` to `n + 1`, then `Var F(π, ·) ≤ A + B 𝔼 π + C² Var π`. -/
theorem variance_prod_le_of_abs_succ_sub_le {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    (hρ : MemLp (fun n : ℕ => (n : ℝ)) 2 ρ) {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsProbabilityMeasure ν] {F : ℕ × β → ℝ} (hF : MemLp F 2 (ρ.prod ν)) {A B : ℝ} {C : ℝ≥0}
    (hV : ∀ n : ℕ, Var[fun ω => F (n, ω); ν] ≤ A + B * n)
    (hC : ∀ n, |∫ ω, F (n + 1, ω) ∂ν - ∫ ω, F (n, ω) ∂ν| ≤ C) :
    Var[F; ρ.prod ν] ≤ A + B * ∫ n, (n : ℝ) ∂ρ + C ^ 2 * Var[fun n : ℕ => (n : ℝ); ρ] := by
  have hn := hρ.integrable one_le_two
  have h1 : ∫ n, Var[fun ω => F (n, ω); ν] ∂ρ ≤ A + B * ∫ n, (n : ℝ) ∂ρ :=
    calc ∫ n, Var[fun ω => F (n, ω); ν] ∂ρ ≤ ∫ n, (A + B * n : ℝ) ∂ρ :=
          integral_mono_of_nonneg (.of_forall fun _ => variance_nonneg _ _)
            ((integrable_const A).add (hn.const_mul B)) (.of_forall hV)
      _ = A + B * ∫ n, (n : ℝ) ∂ρ := by
          rw [integral_add (integrable_const A) (hn.const_mul B), integral_const_mul]
          simp
  rw [variance_prod_eq hF]
  linarith [variance_le_mul_variance_natCast_of_abs_succ_sub_le hρ
    (g := fun n : ℕ => ∫ ω, F (n, ω) ∂ν) hC]

/-- **The variance at a Poisson number of steps.** Let `π ~ Po(r)` be independent of the rest of the
randomness, and let `F (n, ω)` be square integrable. If the variance of `F (n, ·)` is at most
`A + B n` and its mean changes by at most `C` from `n` to `n + 1`, then
`Var F(π, ·) ≤ A + (B + C²) r`. -/
theorem variance_prod_poissonMeasure_le {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsProbabilityMeasure ν] {F : ℕ × β → ℝ} {r : ℝ≥0}
    (hF : MemLp F 2 ((poissonMeasure r).prod ν)) {A B : ℝ} {C : ℝ≥0}
    (hV : ∀ n : ℕ, Var[fun ω => F (n, ω); ν] ≤ A + B * n)
    (hC : ∀ n, |∫ ω, F (n + 1, ω) ∂ν - ∫ ω, F (n, ω) ∂ν| ≤ C) :
    Var[F; (poissonMeasure r).prod ν] ≤ A + (B + C ^ 2) * r := by
  have h := variance_prod_le_of_abs_succ_sub_le (memLp_natCast_poissonMeasure r) hF hV hC
  rw [TauCeti.Probability.integral_natCast_poissonMeasure,
    TauCeti.Probability.variance_natCast_poissonMeasure] at h
  linarith
end ProbabilityTheory
