/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Normalized iterated derivatives

The quotient `iteratedDeriv j W / W` occurs when differentiating marked Gibbs averages under
logarithmic tilts. Its derivatives and bounds depend only on the normalized derivatives of `W`.
The same holds for the derivatives of `log W`, of every order.

## Main results

* `exists_mvPolynomial_iteratedDeriv_log`: the derivative of order `n ≠ 0` of `log W` is a
  polynomial, which does not depend on `W`, in the quotients `iteratedDeriv j W / W`.
* `exists_abs_iteratedDeriv_log_le`: bounds on these quotients bound the derivative of `log W`,
  uniformly in `W`.
-/

@[expose] public section

/-- Every iterated derivative of a measurable function on the field is measurable. -/
theorem Measurable.iteratedDeriv {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜]
    [OpensMeasurableSpace 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] {f : 𝕜 → F} (hf : Measurable f) :
    ∀ j, Measurable (_root_.iteratedDeriv j f)
  | 0 => by rwa [iteratedDeriv_zero]
  | j + 1 => by rw [iteratedDeriv_succ]; exact measurable_deriv _

/-- The quotient rule for an iterated derivative divided by the original function. -/
theorem hasDerivAt_iteratedDeriv_div_self {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {W : 𝕜 → 𝕜} {j : ℕ} {x : 𝕜} (hW : W x ≠ 0) (h₀ : DifferentiableAt 𝕜 W x)
    (hj : DifferentiableAt 𝕜 (iteratedDeriv j W) x) :
    HasDerivAt (fun y => iteratedDeriv j W y / W y)
      (iteratedDeriv (j + 1) W x / W x -
        (iteratedDeriv j W x / W x) * (deriv W x / W x)) x := by
  rw [iteratedDeriv_succ]
  refine (hj.hasDerivAt.div h₀.hasDerivAt hW).congr_deriv ?_
  field_simp

/-- The first two derivatives of the normalized mark of order `j`.
The second derivative uses only normalized marks of orders `j`, `j+1`, `j+2`, `1`, and `2`. -/
theorem hasDerivAt_deriv_iteratedDeriv_div_self {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {W : 𝕜 → 𝕜} {j : ℕ} (hW : ∀ x, W x ≠ 0)
    (h₀ : Differentiable 𝕜 W) (h₁ : Differentiable 𝕜 (deriv W))
    (hj : Differentiable 𝕜 (iteratedDeriv j W))
    (hj₁ : Differentiable 𝕜 (iteratedDeriv (j + 1) W)) (x : 𝕜) :
    HasDerivAt (deriv fun y => iteratedDeriv j W y / W y)
      (iteratedDeriv (j + 2) W x / W x -
        2 * (iteratedDeriv (j + 1) W x / W x) * (iteratedDeriv 1 W x / W x) -
        (iteratedDeriv j W x / W x) * (iteratedDeriv 2 W x / W x) +
        2 * (iteratedDeriv j W x / W x) * (iteratedDeriv 1 W x / W x) ^ 2) x := by
  let Q (i : ℕ) (y : 𝕜) := iteratedDeriv i W y / W y
  have hQ (i : ℕ) (hi : Differentiable 𝕜 (iteratedDeriv i W)) (y : 𝕜) :
      HasDerivAt (Q i) (Q (i + 1) y - Q i y * Q 1 y) y := by
    simpa only [Q, iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_div_self (hW y) (h₀ y) (hi y)
  have hQ₁ : Differentiable 𝕜 (iteratedDeriv 1 W) := by rwa [iteratedDeriv_one]
  have h := (hQ (j + 1) hj₁ x).sub ((hQ j hj x).mul (hQ 1 hQ₁ x))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (hQ j hj y).deriv))
    |>.congr_deriv ?_
  ring

/-- Bounds on normalized derivatives of the weight give two bounded derivatives of each
normalized mark that is at least two orders below the highest available order. -/
theorem differentiable_and_abs_deriv_le_iteratedDeriv_div_self {W : ℝ → ℝ} {j : ℕ}
    (hW : ∀ x, W x ≠ 0) (h₀ : Differentiable ℝ W) (h₁ : Differentiable ℝ (deriv W))
    (hj : Differentiable ℝ (iteratedDeriv j W))
    (hj₁ : Differentiable ℝ (iteratedDeriv (j + 1) W)) {K : ℝ} (hK : 1 ≤ K)
    (hbound : ∀ i ≤ j + 2, ∀ x, |iteratedDeriv i W x / W x| ≤ K) :
    Differentiable ℝ (fun x => iteratedDeriv j W x / W x) ∧
      Differentiable ℝ (deriv fun x => iteratedDeriv j W x / W x) ∧
      (∀ x, |iteratedDeriv j W x / W x| ≤ K) ∧
      (∀ x, |deriv (fun x => iteratedDeriv j W x / W x) x| ≤ 2 * K ^ 2) ∧
      ∀ x, |deriv (deriv fun x => iteratedDeriv j W x / W x) x| ≤ 6 * K ^ 3 := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have h₁b (x : ℝ) : |deriv W x / W x| ≤ K := by
    rw [← iteratedDeriv_one]
    exact hbound 1 (by omega) x
  refine ⟨fun x => (hasDerivAt_iteratedDeriv_div_self (hW x) (h₀ x) (hj x)).differentiableAt,
    fun x => (hasDerivAt_deriv_iteratedDeriv_div_self hW h₀ h₁ hj hj₁ x).differentiableAt,
    fun x => hbound j (by omega) x, ?_, ?_⟩
  · intro x
    rw [(hasDerivAt_iteratedDeriv_div_self (hW x) (h₀ x) (hj x)).deriv]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    calc
      _ ≤ K + K * K := add_le_add (hbound (j + 1) (by omega) x)
        (mul_le_mul (hbound j (by omega) x) (h₁b x) (abs_nonneg _) hK₀)
      _ ≤ 2 * K ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hK hK₀]
  · intro x
    rw [(hasDerivAt_deriv_iteratedDeriv_div_self hW h₀ h₁ hj hj₁ x).deriv]
    let A := iteratedDeriv (j + 2) W x / W x
    let B := iteratedDeriv (j + 1) W x / W x
    let D := iteratedDeriv j W x / W x
    let E := iteratedDeriv 1 W x / W x
    let F := iteratedDeriv 2 W x / W x
    change |A - 2 * B * E - D * F + 2 * D * E ^ 2| ≤ _
    have hE : |E| ≤ K := hbound 1 (by omega) x
    have hE₂ : |E| ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (abs_nonneg E) hE 2
    calc
      _ ≤ |A - 2 * B * E - D * F| + |2 * D * E ^ 2| := abs_add_le _ _
      _ ≤ (|A - 2 * B * E| + |D * F|) + |2 * D * E ^ 2| := by
        gcongr
        exact abs_sub _ _
      _ ≤ (|A| + |2 * B * E|) + |D * F| + |2 * D * E ^ 2| := by
        gcongr
        exact abs_sub _ _
      _ ≤ (K + 2 * K * K) + K * K + 2 * K * K ^ 2 := by
        simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
        have ha : |A| ≤ K := hbound _ le_rfl x
        have hb : |B| ≤ K := hbound _ (by omega) x
        have hd : |D| ≤ K := hbound _ (by omega) x
        have hf : |F| ≤ K := hbound _ (by omega) x
        gcongr
      _ ≤ 6 * K ^ 3 := by
        have hK₂ : K ≤ K ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hK hK₀]
        have hK₃ : K ^ 2 ≤ K ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hK (sq_nonneg K)]
        nlinarith [hK₂.trans hK₃]

/-- The field derivatives of a normalized mark, corrected by the logarithmic tilt,
are the normalized marks of the next two orders. -/
theorem deriv_iteratedDeriv_div_self_add_mul_deriv_log {W : ℝ → ℝ} {j : ℕ}
    (hW : ∀ x, W x ≠ 0) (h₀ : Differentiable ℝ W) (h₁ : Differentiable ℝ (deriv W))
    (hj : Differentiable ℝ (iteratedDeriv j W))
    (hj₁ : Differentiable ℝ (iteratedDeriv (j + 1) W)) (x : ℝ) :
    deriv (fun y => iteratedDeriv j W y / W y) x +
        iteratedDeriv j W x / W x * deriv (fun y => Real.log (W y)) x =
      iteratedDeriv (j + 1) W x / W x ∧
    deriv (deriv fun y => iteratedDeriv j W y / W y) x +
        2 * deriv (fun y => iteratedDeriv j W y / W y) x * deriv (fun y => Real.log (W y)) x +
        iteratedDeriv j W x / W x * deriv (deriv fun y => Real.log (W y)) x +
        iteratedDeriv j W x / W x * deriv (fun y => Real.log (W y)) x ^ 2 =
      iteratedDeriv (j + 2) W x / W x := by
  let Q (i : ℕ) (y : ℝ) := iteratedDeriv i W y / W y
  have hv (y : ℝ) : deriv (fun y => Real.log (W y)) y = Q 1 y := by
    simpa only [Q, iteratedDeriv_one] using ((h₀ y).hasDerivAt.log (hW y)).deriv
  have hfun : deriv (fun y => Real.log (W y)) = Q 1 := funext hv
  have hQ (i : ℕ) (hi : DifferentiableAt ℝ (iteratedDeriv i W) x) :
      deriv (Q i) x = Q (i + 1) x - Q i x * Q 1 x := by
    simpa only [Q, iteratedDeriv_one] using
      (hasDerivAt_iteratedDeriv_div_self (hW x) (h₀ x) hi).deriv
  have hQ₁ : Differentiable ℝ (iteratedDeriv 1 W) := by rwa [iteratedDeriv_one]
  rw [hfun, hQ j (hj x), hQ 1 (hQ₁ x)]
  constructor
  · ring
  · rw [(hasDerivAt_deriv_iteratedDeriv_div_self hW h₀ h₁ hj hj₁ x).deriv]
    ring

open scoped ContDiff

/-- The derivative of order `n ≠ 0` of `log W` is a polynomial in the normalized derivatives of
`W`. The polynomial does not depend on `W`. -/
theorem exists_mvPolynomial_iteratedDeriv_log {n : ℕ} (hn : n ≠ 0) :
    ∃ P : MvPolynomial ℕ ℝ, ∀ W : ℝ → ℝ, ContDiff ℝ ∞ W → (∀ x, W x ≠ 0) → ∀ x,
      iteratedDeriv n (fun y => Real.log (W y)) x =
        MvPolynomial.eval (fun j => iteratedDeriv j W x / W x) P := by
  induction n, Nat.one_le_iff_ne_zero.2 hn using Nat.le_induction with
  | base =>
    refine ⟨MvPolynomial.X 1, fun W hW h0 x => ?_⟩
    rw [MvPolynomial.eval_X, iteratedDeriv_one, iteratedDeriv_one]
    exact (((hW.differentiable (by simp)) x).hasDerivAt.log (h0 x)).deriv
  | succ n hn1 ih =>
    obtain ⟨P, hP⟩ := ih (Nat.one_le_iff_ne_zero.1 hn1)
    set D := MvPolynomial.mkDerivation ℝ fun j : ℕ =>
      (MvPolynomial.X (j + 1) - MvPolynomial.X j * MvPolynomial.X 1 : MvPolynomial ℕ ℝ) with hD
    refine ⟨D P, fun W hW h0 x => ?_⟩
    have key (p : MvPolynomial ℕ ℝ) :
        HasDerivAt (fun y => MvPolynomial.eval (fun j => iteratedDeriv j W y / W y) p)
          (MvPolynomial.eval (fun j => iteratedDeriv j W x / W x) (D p)) x := by
      induction p using MvPolynomial.induction_on with
      | C a => simpa [hD] using hasDerivAt_const x a
      | add p q hp hq => simpa using hp.fun_add hq
      | mul_X p j hp =>
        have hQ := hasDerivAt_iteratedDeriv_div_self (j := j) (h0 x)
          ((hW.differentiable (by simp)) x)
          ((hW.differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _)) x)
        simp only [map_mul, MvPolynomial.eval_X]
        refine (hp.fun_mul hQ).congr_deriv ?_
        simp [hD, Derivation.leibniz, iteratedDeriv_one]
        ring
    rw [iteratedDeriv_succ, funext (hP W hW h0)]
    exact (key P).deriv

/-- **Bounds on the derivatives of a logarithm**: if the normalized derivatives of `W` are bounded
by `K` at a point, then the derivative of order `n ≠ 0` of `log W` at this point is bounded by a
constant which depends only on `n` and `K`. -/
theorem exists_abs_iteratedDeriv_log_le {n : ℕ} (hn : n ≠ 0) (K : ℕ → ℝ) :
    ∃ B : ℝ, ∀ W : ℝ → ℝ, ContDiff ℝ ∞ W → (∀ x, W x ≠ 0) → ∀ x,
      (∀ j, |iteratedDeriv j W x / W x| ≤ K j) →
        |iteratedDeriv n (fun y => Real.log (W y)) x| ≤ B := by
  obtain ⟨P, hP⟩ := exists_mvPolynomial_iteratedDeriv_log hn
  obtain ⟨B, hB⟩ := (isCompact_univ_pi fun j => isCompact_Icc (a := -K j)
    (b := K j)).exists_bound_of_continuousOn (MvPolynomial.continuous_eval P).continuousOn
  refine ⟨B, fun W hW h0 x hx => ?_⟩
  rw [hP W hW h0 x]
  exact hB _ fun j _ => abs_le.1 (hx j)

/-- **The logarithm of a weight with bounded normalized derivatives.** Let the normalized
derivatives `Q i = W⁽ⁱ⁾ / W` of orders `1` and `2` be at most `K ≥ 1`. Then `v = log W` has two
derivatives, `v' = Q 1` and `v'' + v' ^ 2 = Q 2`, and `|v''| ≤ 2 K ^ 2`. -/
theorem deriv_log_eq_iteratedDeriv_div_self {v W : ℝ → ℝ}
    (hv : ∀ x, v x = Real.log (W x)) (hW : ∀ x, W x ≠ 0)
    (h₀ : Differentiable ℝ W) (h₁ : Differentiable ℝ (deriv W)) {K : ℝ} (hK : 1 ≤ K)
    (hK₁ : ∀ x, |iteratedDeriv 1 W x / W x| ≤ K) (hK₂ : ∀ x, |iteratedDeriv 2 W x / W x| ≤ K) :
    Differentiable ℝ v ∧ Differentiable ℝ (deriv v) ∧
      (deriv v = fun x => iteratedDeriv 1 W x / W x) ∧
      (∀ x, deriv (deriv v) x + deriv v x ^ 2 = iteratedDeriv 2 W x / W x) ∧
      ∀ x, |deriv (deriv v) x| ≤ 2 * K ^ 2 := by
  obtain rfl : v = fun x => Real.log (W x) := funext hv
  replace hv (x : ℝ) : HasDerivAt (fun x => Real.log (W x)) (iteratedDeriv 1 W x / W x) x := by
    simpa only [iteratedDeriv_one] using (h₀ x).hasDerivAt.log (hW x)
  have hv₁ : deriv (fun x => Real.log (W x)) = fun x => iteratedDeriv 1 W x / W x :=
    funext fun x => (hv x).deriv
  have hQ (x : ℝ) := hasDerivAt_iteratedDeriv_div_self (j := 1) (hW x) (h₀ x)
    (by simpa only [iteratedDeriv_one] using h₁ x)
  refine ⟨fun x => (hv x).differentiableAt, hv₁ ▸ fun x => (hQ x).differentiableAt, hv₁,
    fun x => ?_, fun x => ?_⟩
  · rw [hv₁, (hQ x).deriv, ← iteratedDeriv_one]
    ring
  · rw [hv₁, (hQ x).deriv, ← iteratedDeriv_one, ← sq]
    have h : |iteratedDeriv 1 W x / W x| ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hK₁ x) 2
    have hK' : K ≤ K ^ 2 := le_self_pow₀ hK two_ne_zero
    refine (abs_sub _ _).trans ?_
    rw [abs_pow]
    linarith [hK₂ x]
