/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
public import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Bounds for derivatives relative to an exponential weight

The derivative of `ψ * exp u` is `(ψ' + ψ u') * exp u`. We call `ψ' + ψ u'` the derivative of
`ψ * exp u` relative to `exp u`. The second relative derivative is `ψ'' + 2 ψ' u' + ψ u'' + ψ u'²`.
This file bounds these functions, and products over a finite set `R` of factors `ψ r` in which one
or two factors are replaced by relative derivatives. Such products are the integrands which
Gaussian integration by parts gives for `|R|` replicas of a Gibbs measure with potential `u`.

## Main statements

* `abs_prod_tiltedDeriv_le`: products with at most two first relative derivatives, when the bounds
  of `ψ r` and `ψ r'` may depend on `r`.
* `abs_tiltedDeriv_le_pow`, `exists_one_le_abs_tiltedDeriv_le`: bounds of the relative derivatives
  of order one and two by one number.
* `abs_mul_mul_tiltedDeriv_prod_le`: products with two derivatives in total, which fall on the
  factors `ψ r` or on further factors `exp u`.
-/

@[expose] public section

/-- One bound for the products of the factors `ψ r` in which no factor, one factor or two factors
are replaced by the derivative `ψ r' + ψ r u'` relative to `exp u`. -/
theorem abs_prod_tiltedDeriv_le {R : Type*} [Fintype R] [DecidableEq R]
    {ψ : R → ℝ → ℝ} {u : ℝ → ℝ} {M₀ M₁ : R → ℝ} {D₁ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r)
    (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁ r) (hD₁ : ∀ x, |deriv u x| ≤ D₁) :
    0 ≤ ∏ r, (M₀ r + (M₁ r + M₀ r * D₁)) ∧
      (∀ x : R → ℝ, |∏ r, ψ r (x r)| ≤ ∏ r, (M₀ r + (M₁ r + M₀ r * D₁))) ∧
      (∀ i, ∀ x : R → ℝ, |(deriv (ψ i) (x i) + ψ i (x i) * deriv u (x i)) *
        ∏ r ∈ Finset.univ.erase i, ψ r (x r)| ≤ ∏ r, (M₀ r + (M₁ r + M₀ r * D₁))) ∧
      ∀ i j, i ≠ j → ∀ x : R → ℝ, |(deriv (ψ i) (x i) + ψ i (x i) * deriv u (x i)) *
        (deriv (ψ j) (x j) + ψ j (x j) * deriv u (x j)) *
        ∏ r ∈ (Finset.univ.erase i).erase j, ψ r (x r)| ≤
          ∏ r, (M₀ r + (M₁ r + M₀ r * D₁)) := by
  let ψ_d (r : R) (x : ℝ) : ℝ := deriv (ψ r) x + ψ r x * deriv u x
  have h0 r : 0 ≤ M₀ r := (abs_nonneg _).trans (hM₀ r 0)
  have h1 r : 0 ≤ M₁ r + M₀ r * D₁ := add_nonneg ((abs_nonneg _).trans (hM₁ r 0))
    (mul_nonneg (h0 r) ((abs_nonneg _).trans (hD₁ 0)))
  let M_ψ (r : R) : ℝ := M₀ r + (M₁ r + M₀ r * D₁)
  have hψ_d r x : |ψ_d r x| ≤ M_ψ r := ((abs_add_le _ _).trans (add_le_add (hM₁ r x)
    (abs_mul_le_mul_of_abs_le (hM₀ r x) (hD₁ x)))).trans (le_add_of_nonneg_left (h0 r))
  have hprod (s : Finset R) (x : R → ℝ) : |∏ r ∈ s, ψ r (x r)| ≤ ∏ r ∈ s, M_ψ r :=
    s.abs_prod_le_prod fun r _ => (hM₀ r _).trans (le_add_of_nonneg_right (h1 r))
  refine ⟨Finset.prod_nonneg fun r _ => add_nonneg (h0 r) (h1 r), hprod _,
    fun i x => (abs_mul_le_mul_of_abs_le (hψ_d i _) (hprod _ x)).trans_eq
      (Finset.mul_prod_erase _ M_ψ (Finset.mem_univ i)), fun i j hij x => ?_⟩
  rw [mul_assoc, ← Finset.mul_prod_erase _ M_ψ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ M_ψ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
  exact abs_mul_le_mul_of_abs_le (hψ_d i _) (abs_mul_le_mul_of_abs_le (hψ_d j _) (hprod _ x))

/-- Bounds for `ψ r`, `u'`, the first two derivatives of `ψ r * exp u` relative to `exp u`, and the
second derivative of `exp u` relative to `exp u`, by powers of one number `B ≥ 1`. -/
theorem abs_tiltedDeriv_le_pow {R : Type*} {ψ : R → ℝ → ℝ} {u : ℝ → ℝ} {M₀ M₁ M₂ D₁ D₂ B : ℝ}
    (hM₀ : ∀ r x, |ψ r x| ≤ M₀) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
    (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) (hB : 1 + |M₀| + |M₁| + |M₂| + |D₁| + |D₂| ≤ B) :
    1 ≤ B ∧ (∀ r x, |ψ r x| ≤ B) ∧ (∀ r x, |deriv (ψ r) x| ≤ B) ∧
      (∀ x, |deriv u x| ≤ B) ∧ (∀ x, |deriv (deriv u) x| ≤ B) ∧
      (∀ r x, |deriv (ψ r) x + ψ r x * deriv u x| ≤ B ^ 2) ∧
      (∀ r x, |deriv (deriv (ψ r)) x + 2 * deriv (ψ r) x * deriv u x +
        ψ r x * deriv (deriv u) x + ψ r x * deriv u x ^ 2| ≤ B ^ 3) ∧
      ∀ x, |deriv (deriv u) x + deriv u x ^ 2| ≤ B ^ 2 := by
  obtain ⟨t, rfl⟩ : ∃ t, B = 1 + t := ⟨B - 1, by ring⟩
  have h (y M : ℝ) (hy : |y| ≤ M) (hM : |M| ≤ t) : |y| ≤ t := hy.trans ((le_abs_self M).trans hM)
  have a0 := abs_nonneg M₀; have a1 := abs_nonneg M₁; have a2 := abs_nonneg M₂
  have a3 := abs_nonneg D₁; have a4 := abs_nonneg D₂
  have ht0 : 0 ≤ t := by linarith only [hB, a0, a1, a2, a3, a4]
  have b0 r x := h _ _ (hM₀ r x) (by linarith only [hB, a1, a2, a3, a4])
  have b1 r x := h _ _ (hM₁ r x) (by linarith only [hB, a0, a2, a3, a4])
  have b2 r x := h _ _ (hM₂ r x) (by linarith only [hB, a0, a1, a3, a4])
  have b3 x := h _ _ (hD₁ x) (by linarith only [hB, a0, a1, a2, a4])
  have b4 x := h _ _ (hD₂ x) (by linarith only [hB, a0, a1, a2, a3])
  have hsq (x : ℝ) : |deriv u x ^ 2| ≤ t ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (b3 x) 2
  have htB : t ≤ 1 + t := le_add_of_nonneg_left zero_le_one
  refine ⟨le_add_of_nonneg_right ht0, fun r x => (b0 r x).trans htB,
    fun r x => (b1 r x).trans htB, fun x => (b3 x).trans htB, fun x => (b4 x).trans htB,
    fun r x => ?_, fun r x => ?_, fun x => ?_⟩
  · refine (abs_add_le _ _).trans ((add_le_add (b1 r x)
      (abs_mul_le_mul_of_abs_le (b0 r x) (b3 x))).trans ?_)
    linarith only [ht0]
  · have h2 : |2 * deriv (ψ r) x| ≤ 2 * t := by
      rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (b1 r x) zero_le_two
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (b2 r x) (abs_mul_le_mul_of_abs_le h2 (b3 x))))
      (abs_mul_le_mul_of_abs_le (b0 r x) (b4 x))))
      (abs_mul_le_mul_of_abs_le (b0 r x) (hsq x))).trans ?_)
    linarith only [ht0, pow_nonneg ht0 2, pow_nonneg ht0 3]
  · refine (abs_add_le _ _).trans ((add_le_add (b4 x) (hsq x)).trans ?_)
    linarith only [ht0]

/-- One bound `B ≥ 1` for all functions in `abs_tiltedDeriv_le_pow`. -/
theorem exists_one_le_abs_tiltedDeriv_le {R : Type*} {ψ : R → ℝ → ℝ} {u : ℝ → ℝ}
    {M₀ M₁ M₂ D₁ D₂ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
    (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) :
    ∃ B : ℝ, 1 ≤ B ∧ (∀ r x, |ψ r x| ≤ B) ∧ (∀ r x, |deriv (ψ r) x| ≤ B) ∧
      (∀ x, |deriv u x| ≤ B) ∧ (∀ x, |deriv (deriv u) x| ≤ B) ∧
      (∀ r x, |deriv (ψ r) x + ψ r x * deriv u x| ≤ B) ∧
      (∀ r x, |deriv (deriv (ψ r)) x + 2 * deriv (ψ r) x * deriv u x +
        ψ r x * deriv (deriv u) x + ψ r x * deriv u x ^ 2| ≤ B) ∧
      ∀ x, |deriv (deriv u) x + deriv u x ^ 2| ≤ B := by
  obtain ⟨hB, h0, h1, d1, d2, h01, h02, d12⟩ := abs_tiltedDeriv_le_pow hM₀ hM₁ hM₂ hD₁ hD₂ le_rfl
  have hB1 := le_self_pow₀ hB three_ne_zero
  have hB2 := pow_le_pow_right₀ hB (Nat.le_succ 2)
  exact ⟨_, one_le_pow₀ hB, fun r x => (h0 r x).trans hB1, fun r x => (h1 r x).trans hB1,
    fun x => (d1 x).trans hB1, fun x => (d2 x).trans hB1, fun r x => (h01 r x).trans hB2, h02,
    fun x => (d12 x).trans hB2⟩

/-- **Pointwise bounds for the integrands of the covariance groups.** A product of `F`, `C` and the
factors of one group is at most `B ^ (|R| + 2) |F| |C|`. The groups contain the products of the
`ψ r`, where up to two derivatives, relative to `exp u`, fall on the factors or on `exp u`. -/
theorem abs_mul_mul_tiltedDeriv_prod_le {R : Type*} [Fintype R] [DecidableEq R] {ψ : R → ℝ → ℝ}
    {u : ℝ → ℝ} {M₀ M₁ M₂ D₁ D₂ B : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀)
    (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁) (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂)
    (hD₁ : ∀ x, |deriv u x| ≤ D₁) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    (hB : 1 + |M₀| + |M₁| + |M₂| + |D₁| + |D₂| ≤ B) (F C : ℝ) (x : R → ℝ) :
    (∀ i, |F * C * ((deriv (deriv (ψ i)) (x i) + 2 * deriv (ψ i) (x i) * deriv u (x i) +
        ψ i (x i) * deriv (deriv u) (x i) + ψ i (x i) * deriv u (x i) ^ 2) *
          ∏ r ∈ Finset.univ.erase i, ψ r (x r))| ≤ B ^ (Fintype.card R + 2) * (|F| * |C|)) ∧
      (∀ i, ∀ j ∈ Finset.univ.erase i, |F * C * ((deriv (ψ i) (x i) + ψ i (x i) * deriv u (x i)) *
        (deriv (ψ j) (x j) + ψ j (x j) * deriv u (x j)) *
          ∏ r ∈ (Finset.univ.erase i).erase j, ψ r (x r))| ≤
            B ^ (Fintype.card R + 2) * (|F| * |C|)) ∧
      (∀ i y, |F * C * ((deriv (ψ i) (x i) + ψ i (x i) * deriv u (x i)) *
        ∏ r ∈ Finset.univ.erase i, ψ r (x r)) * deriv u y| ≤
          B ^ (Fintype.card R + 2) * (|F| * |C|)) ∧
      (∀ y, |F * C * (∏ r, ψ r (x r)) * (deriv (deriv u) y + deriv u y ^ 2)| ≤
        B ^ (Fintype.card R + 2) * (|F| * |C|)) ∧
      ∀ y z, |F * C * (∏ r, ψ r (x r)) * deriv u y * deriv u z| ≤
        B ^ (Fintype.card R + 2) * (|F| * |C|) := by
  obtain ⟨hB1, hψ0, -, hu1, -, hψ1, hψ2, hW⟩ := abs_tiltedDeriv_le_pow hM₀ hM₁ hM₂ hD₁ hD₂ hB
  have hprod (s : Finset R) : |∏ r ∈ s, ψ r (x r)| ≤ B ^ s.card :=
    s.abs_prod_le_pow_card fun r _ => hψ0 r _
  have hu1 (x : ℝ) : |deriv u x| ≤ B ^ 1 := (hu1 x).trans_eq (pow_one B).symm
  have hmul {x y : ℝ} {a b : ℕ} (hx : |x| ≤ B ^ a) (hy : |y| ≤ B ^ b) : |x * y| ≤ B ^ (a + b) :=
    (abs_mul_le_mul_of_abs_le hx hy).trans_eq (pow_add _ _ _).symm
  have hfin {P : ℝ} {k : ℕ} (hP : |P| ≤ B ^ k) (hk : k ≤ Fintype.card R + 2) :
      |F * C * P| ≤ B ^ (Fintype.card R + 2) * (|F| * |C|) := by
    rw [abs_mul, abs_mul, mul_comm (B ^ _)]
    exact mul_le_mul_of_nonneg_left (hP.trans (pow_le_pow_right₀ hB1 hk)) (by positivity)
  have hcard (i : R) : (Finset.univ.erase i).card + 1 = Fintype.card R :=
    Finset.card_erase_add_one (Finset.mem_univ i)
  have huniv : (Finset.univ : Finset R).card = Fintype.card R := Finset.card_univ
  refine ⟨fun i => hfin (hmul (hψ2 i _) (hprod _)) (by have := hcard i; omega),
    fun i j hj => hfin (hmul (hmul (hψ1 i _) (hψ1 j _)) (hprod _))
      (by have := hcard i; have := Finset.card_erase_add_one hj; omega),
    fun i y => ?_, fun y => ?_, fun y z => ?_⟩
  · rw [mul_assoc (F * C)]
    exact hfin (hmul (hmul (hψ1 i _) (hprod _)) (hu1 _)) (by have := hcard i; omega)
  · rw [mul_assoc (F * C)]
    exact hfin (hmul (hprod _) (hW _)) (by omega)
  · rw [mul_assoc (F * C * _), mul_assoc (F * C)]
    exact hfin (hmul (hprod _) (hmul (hu1 _) (hu1 _))) (by omega)
