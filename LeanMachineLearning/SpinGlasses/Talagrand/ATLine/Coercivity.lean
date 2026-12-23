/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.EqualVariancePair
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionConvexity
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogMeanExp
public import LeanMachineLearning.ForMathlib.Probability.Moments.TwoPointHoeffding
public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.CoshStepOverlap
public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.TwoReplicaBound

/-!
# Coercivity of the two-replica bound below the de Almeida–Thouless line

The bound `SpinGlasses.integral_log_sum_exp_pair_le` for the free energy of two replicas with the
overlap `v` depends on parameters. This file chooses the parameters, for every `v`, in such a way
that the bound is smaller than twice the replica symmetric free energy by `κ (v - q)²`, where `q` is
the replica symmetric overlap. The only hypotheses are a positive external field and the strict
de Almeida–Thouless condition.

There are three cases.

* `|v| ≤ q`: a replica symmetric bound. The two fields have the covariance of the overlap `v`. The
  gain comes from the multiplier `lam`, and its coefficient is the de Almeida–Thouless condition.
* `v > q`: one step of the overlap from `q` to `v`. The overlap after the step is estimated in
  `LeanMachineLearning.SpinGlasses.Talagrand.ATLine.CoshStepOverlap`.
* `v < -q`: one step of the overlap from `-q` to `v`, with opposite signs in the two replicas. If
  the step is short, the replica symmetric bound is sufficient. If it is long, the gain comes from
  the strict convexity of the log-partition function and from the magnetization, which is not zero.

## Main declarations

* `SpinGlasses.pairGuerraBound_zero_le`, `SpinGlasses.pairGuerraBound_self_le`,
  `SpinGlasses.pairGuerraBound_neg_le`: the bounds for the three choices of the parameters.
* `SpinGlasses.exists_pos_forall_pairGuerraBound_le`: coercivity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

/-- **A coupling costs at most its mean and half of its square.** -/
theorem pairLogCosh_le_add (lam x y : ℝ) :
    pairLogCosh lam x y ≤ pairLogCosh 0 x y + lam * (Real.tanh x * Real.tanh y) + lam ^ 2 / 2 := by
  have hq : |Real.tanh x * Real.tanh y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one x).le).trans
      (Real.abs_tanh_lt_one y).le
  have h := cosh_add_mul_sinh_mul_exp_neg_le _ hq lam
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add] at h
  rw [← Real.exp_le_exp, exp_pairLogCosh_eq_mul, add_assoc, Real.exp_add]
  refine mul_le_mul_of_nonneg_left (h.trans_eq (congrArg _ (by ring))) (Real.exp_pos _).le

/-- **One step for two equal fields.** The two spins have the same field `x + s z`, and the mean
over `z` is taken with the parameter `1 / 2`. The coupling `lam` is multiplied by the overlap after
the step, and the error is quadratic in `lam`. -/
theorem logMeanExp_pairLogCosh_self_le (lam s x : ℝ) :
    logMeanExp (fun z => pairLogCosh lam (x + s * z) (x + s * z)) (gaussianReal 0 1) (1 / 2) ≤
      2 * Real.log 2 + 2 * Real.log (Real.cosh x) + s ^ 2 +
        lam * coshStep (fun y => Real.tanh y ^ 2) s x + 9 / 16 * lam ^ 2 := by
  have hi := integrable_exp_log_cosh_add_mul x s
  have hg : ∀ᵐ z ∂gaussianReal 0 1, lam / 2 * Real.tanh (x + s * z) ^ 2 ∈
      Set.Icc (min 0 (lam / 2)) (max 0 (lam / 2)) := .of_forall fun z => by
    have h0 := sq_nonneg (Real.tanh (x + s * z))
    have h1 := (Real.tanh_sq_lt_one (x + s * z)).le
    rcases le_total 0 (lam / 2) with hl | hl
    · rw [min_eq_left hl, max_eq_right hl]
      exact ⟨mul_nonneg hl h0, mul_le_of_le_one_right hl h1⟩
    · rw [min_eq_right hl, max_eq_left hl]
      exact ⟨by nlinarith, mul_nonpos_of_nonpos_of_nonneg hl h0⟩
  have hgm : AEStronglyMeasurable (fun z => lam / 2 * Real.tanh (x + s * z) ^ 2)
      (gaussianReal 0 1) := by fun_prop
  have key := log_integral_exp_add_le_of_mem_Icc hi hgm hg
  have hw : (max 0 (lam / 2) - min 0 (lam / 2)) ^ 2 = lam ^ 2 / 4 := by
    rw [max_sub_min_eq_abs, sq_abs]; ring
  have hc := logMeanExp_log_cosh_gaussianReal x s
  rw [logMeanExp_one] at hc
  rw [hw, integral_const_mul, integral_tilted_log_cosh_eq_coshStep (φ := fun y => Real.tanh y ^ 2)
    (by fun_prop) Real.abs_tanh_sq_le_one, hc] at key
  have hint : Integrable (fun z => Real.exp (Real.log (Real.cosh (x + s * z)) +
      lam / 2 * Real.tanh (x + s * z) ^ 2)) (gaussianReal 0 1) := by
    simp only [Real.exp_add]
    refine hi.mul_bdd (c := Real.exp (max 0 (lam / 2)))
      (Real.continuous_exp.comp_aestronglyMeasurable hgm) (hg.mono fun z hz => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 hz.2
  have hle : ∫ z, Real.exp (1 / 2 * pairLogCosh lam (x + s * z) (x + s * z)) ∂gaussianReal 0 1 ≤
      Real.exp (Real.log 2 + lam ^ 2 / 4) * ∫ z, Real.exp (Real.log (Real.cosh (x + s * z)) +
        lam / 2 * Real.tanh (x + s * z) ^ 2) ∂gaussianReal 0 1 := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun z => (Real.exp_pos _).le) (hint.const_mul _)
      (.of_forall fun z => ?_)
    dsimp only
    rw [← Real.exp_add, Real.exp_le_exp]
    have h := pairLogCosh_le_add lam (x + s * z) (x + s * z)
    rw [pairLogCosh_zero] at h
    linarith
  rw [logMeanExp_of_ne_zero (by norm_num)]
  have h1 : Real.log (∫ z, Real.exp (1 / 2 * pairLogCosh lam (x + s * z) (x + s * z))
      ∂gaussianReal 0 1) ≤ Real.log 2 + lam ^ 2 / 4 + Real.log (∫ z,
        Real.exp (Real.log (Real.cosh (x + s * z)) + lam / 2 * Real.tanh (x + s * z) ^ 2)
          ∂gaussianReal 0 1) := by
    rcases (integral_nonneg fun z => (Real.exp_pos
      (1 / 2 * pairLogCosh lam (x + s * z) (x + s * z))).le :
        0 ≤ ∫ z, Real.exp (1 / 2 * pairLogCosh lam (x + s * z) (x + s * z))
          ∂gaussianReal 0 1).eq_or_lt with h0 | h0
    · have := integral_exp_pos hint
      rw [← h0, Real.log_zero]
      exact absurd h0 (integral_exp_pos (by
        simpa using (lipschitzWith_pairLogCosh_add lam x x 1).integrable_exp_mul_gaussianReal
          (1 / 2) 0 s)).ne
    · refine (Real.log_le_log h0 hle).trans_eq ?_
      rw [Real.log_mul (Real.exp_pos _).ne' (integral_exp_pos hint).ne', Real.log_exp]
  norm_num
  linarith

/-- **One step for two opposite fields.** The two spins have the fields `x + s z` and `y - s z`, and
the mean over `z` is taken with the parameter `1 / 2`. The bound is smaller than the sum of the two
free energies after a step, unless the two magnetizations `tanh x` and `tanh y` are opposite. -/
theorem logMeanExp_pairLogCosh_neg_le (s x y : ℝ) :
    logMeanExp (fun z => pairLogCosh 0 (x + s * z) (y - s * z)) (gaussianReal 0 1) (1 / 2) ≤
      2 * Real.log 2 + Real.log (Real.cosh x) + Real.log (Real.cosh y) + s ^ 2 -
        (1 - Real.exp (-(s ^ 2 / 2))) ^ 2 * (Real.tanh x + Real.tanh y) ^ 2 / 4 := by
  set M := Real.exp (-(s ^ 2 / 2)) *
    ∫ z, Real.tanh (s * z) * Real.sinh (s * z) ∂gaussianReal 0 1 with hM
  have h1 := integral_tanh_tilted_log_cosh s x
  have h2 := integral_tanh_tilted_log_cosh (-s) y
  simp only [neg_mul, Real.tanh_neg, Real.sinh_neg, mul_neg, neg_neg, neg_sq, integral_neg] at h2
  have hi2 := integrable_exp_log_cosh_add_mul y (-s)
  simp only [neg_mul] at hi2
  have key := two_mul_log_integral_exp_half_add_le (integrable_exp_log_cosh_add_mul x s) hi2
    (φ := fun z => Real.tanh (s * z)) (by fun_prop)
    (.of_forall fun z => (Real.abs_tanh_lt_one _).le)
  have c1 := logMeanExp_log_cosh_gaussianReal x s
  have c2 := logMeanExp_log_cosh_gaussianReal y (-s)
  rw [logMeanExp_one] at c1 c2
  simp only [neg_mul, neg_sq] at c2
  rw [c1, c2, h1, ← hM, neg_eq_iff_eq_neg.1 h2, ← hM] at key
  have hM0 := one_sub_exp_le_exp_mul_integral_tanh_mul_sinh s
  rw [← hM] at hM0
  have hE : 0 ≤ 1 - Real.exp (-(s ^ 2 / 2)) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith [sq_nonneg s]))
  have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hE hM0 2)
    (sq_nonneg (Real.tanh x + Real.tanh y))
  have he : ∀ z, Real.exp (1 / 2 * pairLogCosh 0 (x + s * z) (y - s * z)) =
      2 * Real.exp ((Real.log (Real.cosh (x + s * z)) + Real.log (Real.cosh (y + -(s * z)))) / 2) :=
    fun z => by
      rw [pairLogCosh_zero, ← sub_eq_add_neg]
      set A := Real.log (Real.cosh (x + s * z))
      set B := Real.log (Real.cosh (y - s * z))
      rw [show 1 / 2 * (2 * Real.log 2 + A + B) = Real.log 2 + (A + B) / 2 by ring, Real.exp_add,
        Real.exp_log two_pos]
  have hpos : 0 < ∫ z, Real.exp ((Real.log (Real.cosh (x + s * z)) +
      Real.log (Real.cosh (y + -(s * z)))) / 2) ∂gaussianReal 0 1 := by
    refine integral_exp_pos (((integrable_exp_log_cosh_add_mul x s).add hi2).mono' (by fun_prop)
      (.of_forall fun z => ?_))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    set A := Real.log (Real.cosh (x + s * z))
    set B := Real.log (Real.cosh (y + -(s * z)))
    rcases le_total A B with h | h
    · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_left (Real.exp_pos A).le)
    · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_right (Real.exp_pos B).le)
  rw [logMeanExp_of_ne_zero (by norm_num)]
  simp only [he]
  rw [integral_const_mul, Real.log_mul two_ne_zero hpos.ne']
  norm_num
  nlinarith

variable {c h q u d s₁ s₂ w v K : ℝ}

/-- A function of the first root field has the mean of the same function of `h + w Z`. -/
private theorem integrable_and_integral_root {F : ℝ → ℝ} (hF : Measurable F)
    (hw : s₁ ^ 2 + s₂ ^ 2 = w ^ 2) (hi : Integrable (fun z => F (h + w * z)) (gaussianReal 0 1)) :
    Integrable (fun y : ℝ × ℝ => F (h + s₁ * y.1 + s₂ * y.2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
      ∫ y : ℝ × ℝ, F (h + s₁ * y.1 + s₂ * y.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
        ∫ z, F (h + w * z) ∂gaussianReal 0 1 := by
  have h1 := integrable_and_integral_comp_add_mul_prod_gaussianReal hF hw.symm hi
  exact ⟨h1.1, (integral_prod _ h1.1).trans h1.2⟩

/-- A function of the second root field has the mean of the same function of `h + w Z`. -/
private theorem integrable_and_integral_root_sub {F : ℝ → ℝ} (hF : Measurable F)
    (hw : s₁ ^ 2 + s₂ ^ 2 = w ^ 2) (hi : Integrable (fun z => F (h + w * z)) (gaussianReal 0 1)) :
    Integrable (fun y : ℝ × ℝ => F (h + s₁ * y.1 - s₂ * y.2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
      ∫ y : ℝ × ℝ, F (h + s₁ * y.1 - s₂ * y.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
        ∫ z, F (h + w * z) ∂gaussianReal 0 1 := by
  simpa only [neg_mul, ← sub_eq_add_neg] using
    integrable_and_integral_root hF (s₂ := -s₂) (by rwa [neg_sq]) hi

private theorem integrable_log_cosh_root (h w : ℝ) :
    Integrable (fun z => Real.log (Real.cosh (h + w * z))) (gaussianReal 0 1) := by
  simpa only [add_comm] using integrable_log_cosh_affine_gaussianReal w h

private theorem integrable_of_abs_le_one {F : ℝ → ℝ} (hF : Measurable F) (h1 : ∀ x, |F x| ≤ 1)
    (h w : ℝ) : Integrable (fun z => F (h + w * z)) (gaussianReal 0 1) :=
  .of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1 (.of_forall fun _ => h1 _)

private theorem integrable_logMeanExp_root (lam h s₁ s₂ e δ m : ℝ) :
    Integrable (fun y : ℝ × ℝ => logMeanExp (fun g => pairLogCosh lam
      (h + s₁ * y.1 + s₂ * y.2 + δ * g) (h + s₁ * y.1 - s₂ * y.2 + e * (δ * g)))
        (gaussianReal 0 1) m) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  obtain ⟨L, hL⟩ := lipschitzWith_logMeanExp_pairLogCosh lam h s₁ s₂ e δ m
  exact hL.integrable_comp (((memLp_id_gaussianReal 1).integrable le_rfl).comp_fst _ |>.prodMk
    (((memLp_id_gaussianReal 1).integrable le_rfl).comp_snd _))

/-- **The replica symmetric bound.** Without a step (`d = 0`) the bound is the replica symmetric
free energy of two independent replicas, with an error of second order in `v - u` and in the
multiplier `lam`, and with a gain which is linear in `lam`. -/
theorem pairGuerraBound_zero_le (hw : s₁ ^ 2 + s₂ ^ 2 = w ^ 2) (c h q u m v lam : ℝ) :
    pairGuerraBound c h q u 1 0 s₁ s₂ lam m v ≤
      2 * Real.log 2 + 2 * ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1 +
        c / 2 * (1 - q) ^ 2 + c / 2 * (v - u) ^ 2 + lam ^ 2 / 2 -
        lam * (v - ∫ y : ℝ × ℝ, Real.tanh (h + s₁ * y.1 + s₂ * y.2) *
          Real.tanh (h + s₁ * y.1 - s₂ * y.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have i1 := integrable_and_integral_root (F := fun x => Real.log (Real.cosh x)) (by fun_prop) hw
    (integrable_log_cosh_root h w)
  have i2 := integrable_and_integral_root_sub (F := fun x => Real.log (Real.cosh x)) (by fun_prop)
    hw (integrable_log_cosh_root h w)
  have i3 : Integrable (fun y : ℝ × ℝ => Real.tanh (h + s₁ * y.1 + s₂ * y.2) *
      Real.tanh (h + s₁ * y.1 - s₂ * y.2)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    .of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1 (.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one _).le).trans
        (Real.abs_tanh_lt_one _).le)
  have hle := integral_mono (integrable_logMeanExp_root lam h s₁ s₂ 1 0 m)
    ((((integrable_const (2 * Real.log 2)).add i1.1).add i2.1).add
      ((i3.const_mul lam).add (integrable_const (lam ^ 2 / 2)))) fun y => by
        simp only [zero_mul, mul_zero, add_zero, logMeanExp_const, Pi.add_apply]
        have h1 := pairLogCosh_le_add lam (h + s₁ * y.1 + s₂ * y.2) (h + s₁ * y.1 - s₂ * y.2)
        rw [pairLogCosh_zero] at h1
        linarith
  rw [integral_add' (((integrable_const _).add i1.1).add i2.1)
      ((i3.const_mul lam).add (integrable_const _)), integral_add' ((integrable_const _).add i1.1)
      i2.1, integral_add' (integrable_const _) i1.1, integral_add' (i3.const_mul lam)
      (integrable_const _), i1.2, i2.2,
    integral_const_mul lam fun y : ℝ × ℝ => Real.tanh (h + s₁ * y.1 + s₂ * y.2) *
      Real.tanh (h + s₁ * y.1 - s₂ * y.2)] at hle
  simp only [integral_const, probReal_univ, one_smul] at hle
  rw [pairGuerraBound_def, mul_zero, Real.sqrt_zero]
  linarith

/-- The mean of `tanh x tanh y` for the two root fields is at least `q - 2 s₂² 𝔼 (1 - tanh²)²`. -/
theorem sub_le_integral_tanh_mul_tanh (hw : s₁ ^ 2 + s₂ ^ 2 = w ^ 2) (h : ℝ) :
    ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 -
        2 * s₂ ^ 2 * ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1 ≤
      ∫ y : ℝ × ℝ, Real.tanh (h + s₁ * y.1 + s₂ * y.2) * Real.tanh (h + s₁ * y.1 - s₂ * y.2)
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hd : deriv Real.tanh = fun x => 1 - Real.tanh x ^ 2 :=
    funext fun x => (Real.hasDerivAt_tanh_one_sub_sq x).deriv
  have key := abs_integral_comp_mul_comp_sub_le_mul_integral_deriv_sq Real.contDiff_tanh
    (fun x => (Real.abs_tanh_lt_one x).le) (M1 := 1) (M2 := 2) (fun x => by
      rw [hd, abs_of_nonneg (sub_nonneg.2 (Real.tanh_sq_lt_one x).le)]
      exact sub_le_self _ (sq_nonneg _)) (fun x => by
      rw [hd, ((Real.hasDerivAt_tanh_sq x).const_sub 1).deriv, abs_neg]
      exact Real.abs_deriv_tanh_sq_le x) h hw
  rw [hd] at key
  linarith [(abs_le.1 key).1]

/-- **The bound for an overlap larger than `q`.** The step of the overlap is `d`, and the two
replicas have the same fields. -/
theorem pairGuerraBound_self_le (hc : 0 ≤ c) (hd : 0 ≤ d) (h q w lam : ℝ) :
    pairGuerraBound c h q q 1 d w 0 lam (1 / 2) (q + d) ≤
      2 * Real.log 2 + 2 * ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1 +
        c / 2 * (1 - q) ^ 2 + 9 / 16 * lam ^ 2 - lam * (q + d -
          ∫ z, coshStep (fun y => Real.tanh y ^ 2) (√(c * d)) (h + w * z) ∂gaussianReal 0 1) := by
  have hw : w ^ 2 + 0 ^ 2 = w ^ 2 := by ring
  have hTm : Measurable (coshStep (fun y => Real.tanh y ^ 2) (√(c * d))) :=
    measurable_coshStep (by fun_prop) _
  have i1 := integrable_and_integral_root (F := fun x => Real.log (Real.cosh x)) (by fun_prop) hw
    (integrable_log_cosh_root h w)
  have i2 := integrable_and_integral_root (F := coshStep (fun y => Real.tanh y ^ 2) (√(c * d))) hTm
    hw (integrable_of_abs_le_one hTm (fun x => abs_coshStep_le Real.abs_tanh_sq_le_one _ x) h w)
  have hle := integral_mono (integrable_logMeanExp_root lam h w 0 1 (√(c * d)) (1 / 2))
    (((i1.1.const_mul 2).add (i2.1.const_mul lam)).add
      (integrable_const (2 * Real.log 2 + √(c * d) ^ 2 + 9 / 16 * lam ^ 2))) fun y => by
        have h1 := logMeanExp_pairLogCosh_self_le lam (√(c * d)) (h + w * y.1 + 0 * y.2)
        simp only [zero_mul, sub_zero, add_zero, one_mul, Pi.add_apply] at h1 ⊢
        linarith
  rw [integral_add' ((i1.1.const_mul 2).add (i2.1.const_mul lam)) (integrable_const _),
    integral_add' (i1.1.const_mul 2) (i2.1.const_mul lam), integral_const_mul, integral_const_mul,
    i1.2, i2.2, Real.sq_sqrt (mul_nonneg hc hd)] at hle
  simp only [integral_const, probReal_univ, one_smul] at hle
  rw [pairGuerraBound_def]
  linarith

/-- **The bound for an overlap smaller than `-q`.** The two replicas have opposite steps. The gain
is the square of the mean magnetization, so it is positive if the external field is not zero. -/
theorem pairGuerraBound_neg_le (hc : 0 ≤ c) (hd : 0 ≤ d) (hw : s₁ ^ 2 + s₂ ^ 2 = w ^ 2) (h q : ℝ) :
    pairGuerraBound c h q (-q) (-1) d s₁ s₂ 0 (1 / 2) (-q - d) ≤
      2 * Real.log 2 + 2 * ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1 +
        c / 2 * (1 - q) ^ 2 - (1 - Real.exp (-(c * d / 2))) ^ 2 *
          (∫ z, Real.tanh (h + w * z) ∂gaussianReal 0 1) ^ 2 := by
  set μ := ∫ z, Real.tanh (h + w * z) ∂gaussianReal 0 1
  set M := (1 - Real.exp (-(c * d / 2))) ^ 2
  have i1 := integrable_and_integral_root (F := fun x => Real.log (Real.cosh x)) (by fun_prop) hw
    (integrable_log_cosh_root h w)
  have i2 := integrable_and_integral_root_sub (F := fun x => Real.log (Real.cosh x)) (by fun_prop)
    hw (integrable_log_cosh_root h w)
  have hT := integrable_of_abs_le_one (F := Real.tanh) (by fun_prop)
    (fun x => (Real.abs_tanh_lt_one x).le) h w
  have i3 := integrable_and_integral_root (F := Real.tanh) (by fun_prop) hw hT
  have i4 := integrable_and_integral_root_sub (F := Real.tanh) (by fun_prop) hw hT
  -- a linear lower bound of the square replaces Jensen's inequality
  have hle := integral_mono (integrable_logMeanExp_root 0 h s₁ s₂ (-1) (√(c * d)) (1 / 2))
    (((i1.1.add i2.1).add ((i3.1.add i4.1).const_mul (-(M * μ)))).add
      (integrable_const (2 * Real.log 2 + √(c * d) ^ 2 + M * μ ^ 2))) fun y => by
        have h1 := logMeanExp_pairLogCosh_neg_le (√(c * d)) (h + s₁ * y.1 + s₂ * y.2)
          (h + s₁ * y.1 - s₂ * y.2)
        rw [Real.sq_sqrt (mul_nonneg hc hd)] at h1 ⊢
        simp only [neg_one_mul, ← sub_eq_add_neg, Pi.add_apply]
        have h2 := mul_nonneg (sq_nonneg (1 - Real.exp (-(c * d / 2)))) (sq_nonneg
          (Real.tanh (h + s₁ * y.1 + s₂ * y.2) + Real.tanh (h + s₁ * y.1 - s₂ * y.2) - 2 * μ))
        refine h1.trans ?_
        change _ - M * _ / 4 ≤ _
        change 0 ≤ M * _ at h2
        linarith
  rw [integral_add' ((i1.1.add i2.1).add ((i3.1.add i4.1).const_mul _)) (integrable_const _),
    integral_add' (i1.1.add i2.1) ((i3.1.add i4.1).const_mul _), integral_add' i1.1 i2.1,
    integral_const_mul, integral_add' i3.1 i4.1, i1.2, i2.2, i3.2, i4.2,
    Real.sq_sqrt (mul_nonneg hc hd)] at hle
  simp only [integral_const, probReal_univ, one_smul] at hle
  rw [pairGuerraBound_def]
  change _ ≤ _ + -(M * μ) * (μ + μ) + (_ + M * μ ^ 2) at hle
  linarith

private theorem integrable_exp_mul_tanh (w a : ℝ) :
    Integrable (fun y => Real.exp (a * y) * Real.tanh (w * y)) (gaussianReal 0 1) :=
  (integrable_exp_mul_gaussianReal a).mul_bdd (c := 1)
    (by fun_prop : Measurable _).aestronglyMeasurable
      (.of_forall fun y => (Real.abs_tanh_lt_one _).le)

/-- The magnetization is positive for a positive external field. -/
theorem integral_tanh_pos {h : ℝ} (hh : 0 < h) (w : ℝ) :
    0 < ∫ z, Real.tanh (h + w * z) ∂gaussianReal 0 1 := by
  have ht (y : ℝ) (hy : 0 < y) : 0 < Real.tanh y := by
    rw [← Real.tanh_zero]; exact Real.tanh_strictMono hy
  rcases eq_or_ne w 0 with rfl | hw
  · simpa using ht h hh
  · exact integral_comp_add_mul_gaussianReal_pos_of_odd (fun y => Real.tanh_neg y) ht hw hh
      (integrable_exp_mul_tanh w)

/-- **Coercivity for an overlap `|v| ≤ q`.** Without a step and with `u = v`, the best multiplier
gives the gap `(1 - c 𝔼 (1 - tanh²)²)² (v - q)² / 2`. -/
private theorem exists_pairGuerraBound_le_of_mem_Icc {a : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hac : a + c * q = w ^ 2) (hq : ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 = q)
    (hA : c * ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1 ≤ 1)
    (hv : v ∈ Set.Icc (-q) q) :
    ∃ s₁ s₂ lam, s₁ ^ 2 + s₂ ^ 2 = w ^ 2 ∧ s₁ ^ 2 - s₂ ^ 2 = a + c * v ∧
      pairGuerraBound c h q v 1 0 s₁ s₂ lam (1 / 2) v ≤
        2 * Real.log 2 + 2 * ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1 +
          c / 2 * (1 - q) ^ 2 -
            (1 - c * ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1) ^ 2 / 2 *
              (v - q) ^ 2 := by
  obtain ⟨h2, h1⟩ := hv
  have hs2 : √(c * (q - v) / 2) ^ 2 = c * (q - v) / 2 :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hc (by linarith)) zero_le_two)
  have hs1 : √(a + c * (q + v) / 2) ^ 2 = a + c * (q + v) / 2 :=
    Real.sq_sqrt (add_nonneg ha (div_nonneg (mul_nonneg hc (by linarith)) zero_le_two))
  have hsw : √(a + c * (q + v) / 2) ^ 2 + √(c * (q - v) / 2) ^ 2 = w ^ 2 := by
    rw [hs1, hs2, ← hac]; ring
  have hG := sub_le_integral_tanh_mul_tanh hsw h
  have key := pairGuerraBound_zero_le hsw c h q v (1 / 2) v
  set A := ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1
  set G := ∫ y : ℝ × ℝ, Real.tanh (h + √(a + c * (q + v) / 2) * y.1 + √(c * (q - v) / 2) * y.2) *
    Real.tanh (h + √(a + c * (q + v) / 2) * y.1 - √(c * (q - v) / 2) * y.2)
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1)
  rw [hq, hs2] at hG
  refine ⟨_, _, v - G, hsw, by rw [hs1, hs2]; ring, (key (v - G)).trans ?_⟩
  have h3 : (1 - c * A) * (q - v) ≤ G - v := by linarith
  have h4 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hA) (by linarith)) h3 2
  linarith

/-- **Coercivity for an overlap `q + d > q`.** If the overlap after the step is at most `q + c d B`
with `c B ≤ 1`, the best multiplier gives the gap `4 / 9 (1 - c B)² d²`. -/
private theorem exists_pairGuerraBound_self_le {B : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hB : c * B ≤ 1)
    (hstep : ∫ z, coshStep (fun y => Real.tanh y ^ 2) (√(c * d)) (h + w * z) ∂gaussianReal 0 1 ≤
      q + c * d * B) :
    ∃ lam, pairGuerraBound c h q q 1 d w 0 lam (1 / 2) (q + d) ≤
      2 * Real.log 2 + 2 * ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1 +
        c / 2 * (1 - q) ^ 2 - 4 / 9 * (1 - c * B) ^ 2 * d ^ 2 := by
  set g := ∫ z, coshStep (fun y => Real.tanh y ^ 2) (√(c * d)) (h + w * z) ∂gaussianReal 0 1
  refine ⟨8 / 9 * (q + d - g), (pairGuerraBound_self_le hc hd h q w _).trans ?_⟩
  have hg : (1 - c * B) * d ≤ q + d - g := by linarith
  have h2 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hB) hd) hg 2
  change _ + _ + _ - 8 / 9 * (q + d - g) * (q + d - g) ≤ _
  linarith

/-- **An overlap `v` slightly smaller than `-q`.** The parameters of the case `v = -q` give the gap
`2 q² (1 - c 𝔼 (1 - tanh²)²)²`, up to the error `c (v + q)² / 2`. -/
private theorem exists_pairGuerraBound_le_of_le_neg {a : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hq0 : 0 ≤ q) (hac : a + c * q = w ^ 2)
    (hq : ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 = q)
    (hA : c * ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1 ≤ 1) (hv : v ≤ -q) :
    ∃ lam, pairGuerraBound c h q (-q) 1 0 (√a) (√(c * q)) lam (1 / 2) v ≤
      2 * Real.log 2 + 2 * ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1 +
        c / 2 * (1 - q) ^ 2 + c / 2 * (v + q) ^ 2 -
          2 * (q * (1 - c * ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1)) ^ 2 := by
  have hsw : √a ^ 2 + √(c * q) ^ 2 = w ^ 2 := by
    rw [Real.sq_sqrt ha, Real.sq_sqrt (mul_nonneg hc hq0), hac]
  have hG := sub_le_integral_tanh_mul_tanh hsw h
  have key := pairGuerraBound_zero_le hsw c h q (-q) (1 / 2) v
  set A := ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1
  set G := ∫ y : ℝ × ℝ, Real.tanh (h + √a * y.1 + √(c * q) * y.2) *
    Real.tanh (h + √a * y.1 - √(c * q) * y.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1)
  rw [hq, Real.sq_sqrt (mul_nonneg hc hq0)] at hG
  refine ⟨v - G, (key (v - G)).trans ?_⟩
  have h4 : 2 * (q * (1 - c * A)) ≤ G - v := by linarith
  have h5 := pow_le_pow_left₀ (mul_nonneg zero_le_two (mul_nonneg hq0 (sub_nonneg.2 hA))) h4 2
  rw [sub_neg_eq_add]
  linarith

/-- **Coercivity of the two-replica bound.** Let `q = 𝔼 tanh² (h + w Z)` with `w² = K q` and
`h > 0`, and assume the strict de Almeida–Thouless condition `K 𝔼 (1 - tanh² (h + w Z))² < 1`. Then
there is one constant `κ > 0` such that, for all points `(a, c)` of the path `a + c q = K q` and all
overlaps `v`, some choice of the parameters makes the two-replica bound smaller than twice the
replica symmetric free energy by `κ (v - q)²`. The parameter of the cascade is always `1 / 2`. -/
theorem exists_pos_forall_pairGuerraBound_le {K h q w : ℝ} (hh : 0 < h)
    (hwq : w ^ 2 = K * q) (hq : ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : K * ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) :
    ∃ κ > 0, ∀ a c, 0 ≤ a → 0 ≤ c → a + c * q = w ^ 2 → ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      ∃ u e d s₁ s₂ lam, 0 ≤ d ∧ e ^ 2 = 1 ∧ 0 ≤ q + e * u + d ∧ s₁ ^ 2 + s₂ ^ 2 = a + c * q ∧
        s₁ ^ 2 - s₂ ^ 2 = a + c * u ∧ pairGuerraBound c h q u e d s₁ s₂ lam (1 / 2) v ≤
          2 * Real.log 2 + 2 * ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1 +
            c / 2 * (1 - q) ^ 2 - κ * (v - q) ^ 2 := by
  set A := ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1 with hA
  set V := 2 * Real.log 2 + 2 * ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1
  set μ := ∫ z, Real.tanh (h + w * z) ∂gaussianReal 0 1
  have hμ : 0 < μ := integral_tanh_pos hh w
  have hA0 : 0 ≤ A := integral_nonneg fun z => sq_nonneg _
  -- `0 < q ≤ 1`
  have hq0 : 0 < q := by
    have h1 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (μ := gaussianReal 0 1)
      (f := fun z => Real.tanh (h + w * z)) (g := fun _ => 1)
      (.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1
        (.of_forall fun z => (Real.abs_tanh_lt_one _).le)) (memLp_const 1)
    simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul, hq] at h1
    exact (pow_pos hμ 2).trans_le h1
  have hq1 : q ≤ 1 := by
    have h1 := integral_mono (integrable_of_abs_le_one (F := fun y => Real.tanh y ^ 2)
      (by fun_prop) Real.abs_tanh_sq_le_one h w) (integrable_const 1)
        fun z => (Real.tanh_sq_lt_one (h + w * z)).le
    simpa only [hq, integral_const, probReal_univ, one_smul] using h1
  -- the constant of the step of the overlap
  obtain ⟨B, hB1, hB⟩ : ∃ B, K * B < 1 ∧ 0 ≤ B ∧ ∀ s, 0 ≤ s →
      ∫ z, coshStep (fun y => Real.tanh y ^ 2) s (h + w * z) ∂gaussianReal 0 1 ≤ q + s ^ 2 * B := by
    rcases le_or_gt |h| (w ^ 2) with h1 | h1
    · refine ⟨A, hAT, hA0, fun s hs => ?_⟩
      simpa only [hq, ← hA] using integral_coshStep_tanh_sq_gaussianReal_le h1 hs
    · refine ⟨1 - q, ?_, sub_nonneg.2 hq1, fun s hs => ?_⟩
      · have h2 := sq_mul_one_sub_integral_tanh_sq_lt h1
        rw [hq, hwq] at h2
        exact lt_of_mul_lt_mul_left (by linarith) hq0.le
      · simpa only [hq] using integral_coshStep_tanh_sq_le (μ := gaussianReal 0 1)
          (X := fun z => h + w * z) (by fun_prop) hs
  set δ := 1 - K * A with hδ
  set δ' := 1 - K * B with hδ'
  have hδ0 : 0 < δ := sub_pos.2 hAT
  have hδ0' : 0 < δ' := sub_pos.2 hB1
  set M := 1 - Real.exp (-(q ^ 2 * δ ^ 2)) with hM
  have hM0 : 0 < M := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity)))
  refine ⟨min (min (δ ^ 2 / 2) (4 / 9 * δ' ^ 2)) (min (q ^ 2 * δ ^ 2 / 4) (M ^ 2 * μ ^ 2 / 4)),
    by positivity, fun a c ha hc hac v hv => ?_⟩
  set κ := min (min (δ ^ 2 / 2) (4 / 9 * δ' ^ 2)) (min (q ^ 2 * δ ^ 2 / 4) (M ^ 2 * μ ^ 2 / 4))
  have hκ1 : κ ≤ δ ^ 2 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ 4 / 9 * δ' ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hκ3 : κ ≤ q ^ 2 * δ ^ 2 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ4 : κ ≤ M ^ 2 * μ ^ 2 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hcK : c ≤ K := le_of_mul_le_mul_right (by linarith [hac.trans hwq]) hq0
  have hvq : (v - q) ^ 2 ≤ 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact sq_le_sq' (by linarith [hv.1]) (by linarith [hv.2])
  have hcA : δ ≤ 1 - c * A := sub_le_sub_left (mul_le_mul_of_nonneg_right hcK hA0) 1
  have hcA1 : c * A ≤ 1 := by linarith
  rcases lt_or_ge q v with h1 | h1
  · -- the overlap `v > q`
    have hd : 0 ≤ v - q := by linarith
    have hs := hB.2 (√(c * (v - q))) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (mul_nonneg hc hd)] at hs
    have hcB : δ' ≤ 1 - c * B := sub_le_sub_left (mul_le_mul_of_nonneg_right hcK hB.1) 1
    obtain ⟨lam, key⟩ := exists_pairGuerraBound_self_le hc hd (by linarith) hs
    rw [add_sub_cancel] at key
    refine ⟨q, 1, v - q, w, 0, lam, hd, one_pow 2, by linarith, by rw [hac]; ring,
      by rw [hac]; ring, key.trans (sub_le_sub_left ?_ _)⟩
    have h2 := pow_le_pow_left₀ hδ0'.le hcB 2
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rcases le_or_gt (-q) v with h2 | h2
  · -- the overlap `|v| ≤ q`
    obtain ⟨s₁, s₂, lam, hs, hs', key⟩ :=
      exists_pairGuerraBound_le_of_mem_Icc ha hc hac hq hcA1 ⟨h2, h1⟩
    refine ⟨v, 1, 0, s₁, s₂, lam, le_rfl, one_pow 2, by linarith, hs.trans hac.symm, hs',
      key.trans (sub_le_sub_left ?_ _)⟩
    have h3 := pow_le_pow_left₀ hδ0.le hcA 2
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  -- the overlap `v < -q`
  have hsw : √a ^ 2 + √(c * q) ^ 2 = w ^ 2 := by
    rw [Real.sq_sqrt ha, Real.sq_sqrt (mul_nonneg hc hq0.le), hac]
  have hsw' : √a ^ 2 - √(c * q) ^ 2 = a + c * -q := by
    rw [Real.sq_sqrt ha, Real.sq_sqrt (mul_nonneg hc hq0.le)]; ring
  have hy : 0 ≤ -v - q := by linarith
  have hy1 : -v - q ≤ 1 := by linarith [hv.1]
  rcases le_or_gt (c * (v + q) ^ 2) (2 * (q ^ 2 * δ ^ 2)) with h3 | h3
  · obtain ⟨lam, key⟩ := exists_pairGuerraBound_le_of_le_neg ha hc hq0.le hac hq hcA1 h2.le
    refine ⟨-q, 1, 0, _, _, lam, le_rfl, one_pow 2, by linarith, hsw.trans hac.symm, hsw',
      key.trans ?_⟩
    have h5 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hcA hq0.le) 2
    have h6 := mul_le_mul hκ3 hvq (sq_nonneg _) (by positivity)
    linarith
  · refine ⟨-q, -1, -v - q, √a, √(c * q), 0, hy, by norm_num, by linarith, hsw.trans hac.symm,
      hsw', ?_⟩
    have key := pairGuerraBound_neg_le hc hy hsw h q
    rw [show -q - (-v - q) = v by ring] at key
    refine key.trans ?_
    have h4 : M ≤ 1 - Real.exp (-(c * (-v - q) / 2)) := by
      refine sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg ?_)) 1
      have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hy hy1) hc
      linarith
    have h5 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM0.le h4 2) (sq_nonneg μ)
    have h6 := mul_le_mul hκ4 hvq (sq_nonneg _) (by positivity)
    change V + _ - _ * μ ^ 2 ≤ _
    linarith

end SpinGlasses
