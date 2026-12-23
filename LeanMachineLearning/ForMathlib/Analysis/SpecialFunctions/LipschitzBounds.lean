/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.MeanValue
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh

/-!
# Elementary Lipschitz bounds for powers, roots, logarithms and hyperbolic functions

* `abs_pow_sub_pow_le_of_abs_le_one`: `x ↦ x ^ n` is `n`-Lipschitz on `[-1, 1]`, in any ordered
  commutative ring.
* `mul_abs_pow_sub_pow_le`: `M |x ^ n - y ^ n| ≤ n M ^ n |x - y|` for `|x|, |y| ≤ M`.
* `abs_pow_mul_sub_pow_mul_le`: `|x ^ n a - y ^ n b| ≤ m ^ n (n d + c)`.
* `abs_sqrt_sub_sqrt_le_sqrt_abs_sub`: `|√a - √b| ≤ √|a - b|` for all real `a, b`.
* `abs_inv_cosh_sub_le`, `abs_inv_cosh_pow_sub_le`: `sech` is 1-Lipschitz and `sech ^ n` is
  `n`-Lipschitz.
* `abs_tanh_pow_four_sub_le`: `tanh ^ 4` is 4-Lipschitz.
* `abs_sinh_sub_sinh_le_cosh_mul`, `abs_cosh_sub_cosh_le_sinh_mul`: on `[-M, M]`, `sinh` is
  `cosh M`-Lipschitz and `cosh` is `sinh M`-Lipschitz (Krzakala--Zdeborová, Appendix 1.C).
* `Real.abs_sinh_sub_self_le`: `|sinh x - x| ≤ |x| ^ 3 / 2 * cosh (x / 2) ^ 2`.
* `Real.lipschitzOnWith_log_Ici`: `log` is `δ⁻¹`-Lipschitz on `[δ, ∞)`, for `δ > 0`.

These were first written for the Lipschitz estimates of Hanen's theorem
(`SpinGlasses/Talagrand/Hanen/SKHanenLeadingShift.lean`).
-/

@[expose] public section

/-- `x ↦ x ^ n` is `n`-Lipschitz on `[-1, 1]`, in any ordered commutative ring (a corollary of
Mathlib's `abs_pow_sub_pow_le`). -/
theorem abs_pow_sub_pow_le_of_abs_le_one {R : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedRing R] (n : ℕ) {a b : R} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a ^ n - b ^ n| ≤ n * |a - b| := by
  have hm : max |a| |b| ^ (n - 1) ≤ 1 :=
    pow_le_one₀ (le_max_of_le_left (abs_nonneg a)) (max_le ha hb)
  calc |a ^ n - b ^ n| ≤ |a - b| * n * max |a| |b| ^ (n - 1) := abs_pow_sub_pow_le a b n
    _ ≤ |a - b| * n * 1 := by gcongr
    _ = n * |a - b| := by ring

/-- `M |x ^ n - y ^ n| ≤ n M ^ n |x - y|` for `|x|, |y| ≤ M`, in any ordered commutative ring;
stated without a subtraction in the exponent. -/
theorem mul_abs_pow_sub_pow_le {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {x y M : R} (hx : |x| ≤ M) (hy : |y| ≤ M) (n : ℕ) :
    M * |x ^ n - y ^ n| ≤ n * M ^ n * |x - y| := by
  have hM : 0 ≤ M := (abs_nonneg x).trans hx
  rcases n with _ | n
  · simp
  have hm : max |x| |y| ^ n ≤ M ^ n :=
    pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg x)) (max_le hx hy) n
  calc M * |x ^ (n + 1) - y ^ (n + 1)| ≤ M * (|x - y| * ↑(n + 1) * max |x| |y| ^ n) := by
        simpa using mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le x y (n + 1)) hM
    _ ≤ M * (|x - y| * ↑(n + 1) * M ^ n) := by gcongr
    _ = ↑(n + 1) * M ^ (n + 1) * |x - y| := by ring

/-- If `|x|, |y| ≤ m`, `|x - y| ≤ m d`, `|a| ≤ 1` and `|a - b| ≤ c`, then
`|x ^ n a - y ^ n b| ≤ m ^ n (n d + c)`. -/
theorem abs_pow_mul_sub_pow_mul_le {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {x y m d a b c : R} (hx : |x| ≤ m) (hy : |y| ≤ m) (hxy : |x - y| ≤ m * d) (ha : |a| ≤ 1)
    (hab : |a - b| ≤ c) (n : ℕ) : |x ^ n * a - y ^ n * b| ≤ m ^ n * (n * d + c) := by
  have hm : 0 ≤ m := (abs_nonneg x).trans hx
  have h1 : |x ^ n - y ^ n| ≤ m ^ n * (n * d) := by
    rcases hm.eq_or_lt with rfl | hm0
    · obtain rfl := abs_nonpos_iff.1 hx
      obtain rfl := abs_nonpos_iff.1 hy
      cases n <;> simp
    · refine le_of_mul_le_mul_left ((mul_abs_pow_sub_pow_le hx hy n).trans ?_) hm0
      calc (n : R) * m ^ n * |x - y| ≤ n * m ^ n * (m * d) := by gcongr
        _ = _ := by ring
  have h2 : |y ^ n| ≤ m ^ n := (abs_pow y n).trans_le (pow_le_pow_left₀ (abs_nonneg y) hy n)
  calc |x ^ n * a - y ^ n * b| = |(x ^ n - y ^ n) * a + y ^ n * (a - b)| := by ring_nf
    _ ≤ |x ^ n - y ^ n| * |a| + |y ^ n| * |a - b| := by
      rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ m ^ n * (n * d) * 1 + m ^ n * c := by
      gcongr
      exact (abs_nonneg _).trans h1
    _ = _ := by ring

/-- `|√a - √b| ≤ √|a - b|` for all real `a, b` (`Real.sqrt` is `0` on negative numbers). -/
theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub (a b : ℝ) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| :=
  Real.abs_le_sqrt (Real.sq_sqrt_sub_le_abs_sub a b)

/-- The hyperbolic secant is 1-Lipschitz. -/
theorem abs_inv_cosh_sub_le (u v : ℝ) : |(Real.cosh u)⁻¹ - (Real.cosh v)⁻¹| ≤ |u - v| := by
  have hd : ∀ x : ℝ, HasDerivAt (fun u => (Real.cosh u)⁻¹)
      (-(Real.sinh x) / (Real.cosh x) ^ 2) x := fun x =>
    (Real.hasDerivAt_cosh x).inv (Real.cosh_pos x).ne'
  have hb : ∀ x ∈ (Set.univ : Set ℝ), ‖deriv (fun u => (Real.cosh u)⁻¹) x‖ ≤ 1 := by
    intro x _
    rw [(hd x).deriv, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ Real.cosh x ^ 2)]
    have hc := Real.one_le_cosh x
    have hs := Real.abs_sinh_le_cosh x
    rw [div_le_one (by positivity)]
    nlinarith
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun u => (Real.cosh u)⁻¹)
    (fun x _ => (hd x).differentiableAt) hb convex_univ (Set.mem_univ v) (Set.mem_univ u)
  simpa [Real.norm_eq_abs] using this

/-- `u ↦ (cosh u ^ n)⁻¹` is `n`-Lipschitz. -/
theorem abs_inv_cosh_pow_sub_le (n : ℕ) (u v : ℝ) :
    |(Real.cosh u ^ n)⁻¹ - (Real.cosh v ^ n)⁻¹| ≤ n * |u - v| := by
  have hm (x : ℝ) : |(Real.cosh x)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_cosh x)
  rw [← inv_pow, ← inv_pow]
  exact (abs_pow_sub_pow_le_of_abs_le_one n (hm u) (hm v)).trans
    (mul_le_mul_of_nonneg_left (abs_inv_cosh_sub_le u v) (Nat.cast_nonneg n))

/-- `tanh ^ 4` is 4-Lipschitz. -/
theorem abs_tanh_pow_four_sub_le (u v : ℝ) :
    |Real.tanh u ^ 4 - Real.tanh v ^ 4| ≤ 4 * |u - v| := by
  have h := abs_pow_sub_pow_le_of_abs_le_one 4 (Real.abs_tanh_lt_one u).le
    (Real.abs_tanh_lt_one v).le
  exact h.trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left (Real.abs_tanh_sub_tanh_le u v) (by norm_num))

/-- `sinh` is `cosh M`-Lipschitz on `[-M, M]`. -/
theorem abs_sinh_sub_sinh_le_cosh_mul {M x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |Real.sinh x - Real.sinh y| ≤ Real.cosh M * |x - y| := by
  have hM : ∀ t ∈ Set.Icc (-M) M, ‖Real.cosh t‖ ≤ Real.cosh M := fun t ht => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos t)]
    exact Real.cosh_le_cosh.2 (by
      rw [abs_of_nonneg (by linarith [abs_nonneg x, ht.1, ht.2, neg_abs_le x, le_abs_self x] :
        0 ≤ M)]
      exact abs_le.2 ⟨ht.1, ht.2⟩)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.sinh)
    (f' := Real.cosh) (s := Set.Icc (-M) M) (C := Real.cosh M)
    (fun t _ => (Real.hasDerivAt_sinh t).hasDerivWithinAt) hM (convex_Icc _ _)
    (abs_le.1 hy) (abs_le.1 hx)
  simpa [Real.norm_eq_abs, abs_sub_comm] using h

/-- `sinh x ≤ x cosh x` in absolute value. -/
theorem Real.abs_sinh_le_abs_mul_cosh (x : ℝ) : |Real.sinh x| ≤ |x| * Real.cosh x := by
  have h := abs_sinh_sub_sinh_le_cosh_mul (M := |x|) (x := x) (y := 0) le_rfl (by simp)
  simpa [mul_comm, Real.cosh_abs] using h

/-- **Cubic remainder of `sinh`:** `|sinh x - x| ≤ |x| ^ 3 / 2 * cosh (x / 2) ^ 2`. -/
theorem Real.abs_sinh_sub_self_le (x : ℝ) :
    |Real.sinh x - x| ≤ |x| ^ 3 / 2 * Real.cosh (x / 2) ^ 2 := by
  wlog hx : 0 ≤ x
  · have := this (-x) (by linarith)
    rwa [Real.sinh_neg, neg_div, Real.cosh_neg, abs_neg, neg_sub_neg, abs_sub_comm] at this
  have h1 : Real.sinh x ≤ x * Real.cosh x := by
    simpa [abs_of_nonneg hx, abs_of_nonneg (Real.sinh_nonneg_iff.2 hx)] using
      Real.abs_sinh_le_abs_mul_cosh x
  have h2 : Real.sinh (x / 2) ^ 2 ≤ (x / 2) ^ 2 * Real.cosh (x / 2) ^ 2 := by
    rw [← mul_pow]
    exact sq_le_sq.2 (by
      rw [abs_mul, abs_of_pos (Real.cosh_pos _)]
      exact Real.abs_sinh_le_abs_mul_cosh (x / 2))
  have h3 : Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
    have := Real.cosh_two_mul (x / 2)
    rw [mul_div_cancel₀ x two_ne_zero, Real.cosh_sq'] at this
    linarith
  rw [abs_of_nonneg (sub_nonneg.2 (Real.self_le_sinh_iff.2 hx)), abs_of_nonneg hx]
  calc Real.sinh x - x ≤ x * (2 * Real.sinh (x / 2) ^ 2) := by rw [h3] at h1; linarith
    _ ≤ x * (2 * ((x / 2) ^ 2 * Real.cosh (x / 2) ^ 2)) := by gcongr
    _ = _ := by ring

/-- `cosh` is `sinh M`-Lipschitz on `[-M, M]`. -/
theorem abs_cosh_sub_cosh_le_sinh_mul {M x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |Real.cosh x - Real.cosh y| ≤ Real.sinh M * |x - y| := by
  have hM : ∀ t ∈ Set.Icc (-M) M, ‖Real.sinh t‖ ≤ Real.sinh M := fun t ht => by
    rw [Real.norm_eq_abs]
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg (Real.sinh_nonneg_iff.2 h)]
      exact Real.sinh_le_sinh.2 ht.2
    · rw [abs_of_nonpos (Real.sinh_nonpos_iff.2 h), ← Real.sinh_neg]
      exact Real.sinh_le_sinh.2 (by linarith [ht.1])
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.cosh)
    (f' := Real.sinh) (s := Set.Icc (-M) M) (C := Real.sinh M)
    (fun t _ => (Real.hasDerivAt_cosh t).hasDerivWithinAt) hM (convex_Icc _ _)
    (abs_le.1 hy) (abs_le.1 hx)
  simpa [Real.norm_eq_abs, abs_sub_comm] using h

/-- The logarithm is `δ⁻¹`-Lipschitz on `[δ, ∞)`, for `δ > 0`. -/
theorem Real.lipschitzOnWith_log_Ici {δ : NNReal} (hδ : 0 < δ) :
    LipschitzOnWith δ⁻¹ Real.log (Set.Ici (δ : ℝ)) := by
  refine (convex_Ici _).lipschitzOnWith_of_nnNorm_deriv_le
    (fun x hx => differentiableAt_log ((NNReal.coe_pos.2 hδ).trans_le hx).ne') fun x hx => ?_
  have hx0 : 0 < x := (NNReal.coe_pos.2 hδ).trans_le hx
  rw [deriv_log, ← NNReal.coe_le_coe, coe_nnNorm, norm_inv, Real.norm_eq_abs, abs_of_pos hx0,
    NNReal.coe_inv]
  exact inv_anti₀ (NNReal.coe_pos.2 hδ) hx
