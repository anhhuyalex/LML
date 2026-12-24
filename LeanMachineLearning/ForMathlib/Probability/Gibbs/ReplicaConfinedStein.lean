/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedSteinCoord
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Update
public import TauCeti.Data.Finset.Option

/-!
# Interpolation along `√v` for confined extended replica Gibbs states

Given a field `S_v(w, (x, ξ)) = √v (X x ⬝ᵥ w) + √(1 - v) (Y ⬝ᵥ w + c_ξ ξ)` and a nonpositive
potential `u ≤ 0`, this file differentiates the `R`-replica expectations of unbounded observables
of polynomial growth along `v ∈ (0, 1)`, using the Stein formula of
`Gibbs/ReplicaConfinedSteinCoord`. The confinement setting is described in
`Gibbs/ReplicaConfinedGaussianProduct`.

## Main statements

* `MeasureTheory.integral_sqrt_path_velocity_mul_prod_pi_tilted`: integration by parts for the
  velocity of the path in one replica.
* `MeasureTheory.hasDerivAt_integral_pi_tilted_prod_gaussianReal_sqrt`: the derivative in `v` of
  the `w`-averaged `R`-replica expectation.
* `MeasureTheory.exists_forall_abs_integral_pi_tilted_prod_gaussianReal_sqrt_le`: one integrable
  function of `w` bounds the replica expectations at all `v ∈ [0, 1]`.
* `MeasureTheory.hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt`: differentiation
  in `v ∈ (0, 1)` and Gaussian integration by parts of the disorder-averaged `R`-replica
  expectation along `S_v`, producing the continuous-spin four-group covariance formula (the
  model-free core of Talagrand's Lemma 3.2.8 and of the second-order cavity step in Theorem 3.2.14).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology BigOperators

namespace MeasureTheory

section ConfinedExtended

variable {E K R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

private theorem abs_sqrt_le_one {x : ℝ} (hx : x ≤ 1) : |Real.sqrt x| ≤ 1 :=
  (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (Real.sqrt_le_one.2 hx)

/-- The coefficients of the square-root path are bounded on the unit ball, uniformly in
`v ∈ [0, 1]`. -/
theorem abs_sqrt_path_coeff_le_of_norm_le_one {E K : Type*} [SeminormedAddCommGroup E]
    [Fintype K] {X : E → K → ℝ} {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (Y : K → ℝ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (k : K) (x : E) (hx : ‖x‖ ≤ 1) :
    |Real.sqrt v * X x k + Real.sqrt (1 - v) * Y k| ≤ |L_X| * 2 ^ n_X + ∑ j, |Y j| := by
  have hX : |X x k| ≤ |L_X| * 2 ^ n_X :=
    (norm_le_mul_two_pow_of_norm_le_one (f := fun x => X x k) (hXb k) hx).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  exact (abs_add_le _ _).trans ((add_le_add (abs_mul_le_mul_of_abs_le (abs_sqrt_le_one hv1) hX)
    (abs_mul_le_mul_of_abs_le (abs_sqrt_le_one (by linarith))
      (Finset.single_le_sum (f := fun j => |Y j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k)))).trans_eq (by rw [one_mul, one_mul]))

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
private theorem exists_one_le_abs_tiltedDeriv_le {R : Type*} {ψ : R → ℝ → ℝ} {u : ℝ → ℝ}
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

/-- The algebra which combines the integrations by parts of the `R`-replica terms and of the
normalization term. -/
private theorem sum_sub_mul_eq_half_mul [Fintype R] [DecidableEq R] {n L' D' Q : ℝ}
    {L D F F' : R → ℝ} {O : R → R → ℝ}
    (h : ∀ i, L i = 1 / 2 * (D i + ∑ j ∈ Finset.univ.erase i, O i j - n * F i))
    (h' : L' = 1 / 2 * (D' + ∑ j, F' j - (n + 1) * Q)) :
    ∑ i, L i - n * L' = 1 / 2 * (∑ i, D i + ∑ i, ∑ j ∈ Finset.univ.erase i, O i j -
      n * ∑ i, F i - n * D' - n * ∑ j, F' j + n * (n + 1) * Q) := by
  simp only [h, h', ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- A bound for the combination of the six covariance groups by separate bounds of the groups. The
coefficients are at most `(n + 1) ^ 2`. -/
theorem abs_half_mul_covariance_groups_le {n p a b c d e g a' b' c' d' e' g' : ℝ}
    (hn : 0 ≤ n) (ha : |a| ≤ p * a') (hb : |b| ≤ p * b') (hc : |c| ≤ p * c') (hd : |d| ≤ p * d')
    (he : |e| ≤ p * e') (hg : |g| ≤ p * g') :
    |1 / 2 * (a + b - n * c - n * d - n * e + n * (n + 1) * g)| ≤
      (n + 1) ^ 2 * p * (a' + b' + c' + d' + e' + g') := by
  have h {q x x' : ℝ} (hq : 0 ≤ q) (hqn : q ≤ (n + 1) ^ 2) (hx : |x| ≤ p * x') :
      |q * x| ≤ (n + 1) ^ 2 * (p * x') :=
    abs_mul_le_mul_of_abs_le ((abs_of_nonneg hq).trans_le hqn) hx
  have h1 : 1 ≤ (n + 1) ^ 2 := one_le_pow₀ (le_add_of_nonneg_left hn)
  have hn1 : n ≤ (n + 1) ^ 2 := by linarith only [sq_nonneg n, hn]
  have ha := h zero_le_one h1 ha
  have hb := h zero_le_one h1 hb
  have hc := h hn hn1 hc
  have hd := h hn hn1 hd
  have he := h hn hn1 he
  have hg := h (q := n * (n + 1)) (by positivity) (by linarith only [hn]) hg
  rw [one_mul] at ha hb
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans ?_
  linarith only [ha, hb, hc, hd, he, hg, abs_add_le (a + b - n * c - n * d - n * e)
    (n * (n + 1) * g), abs_sub (a + b - n * c - n * d) (n * e), abs_sub (a + b - n * c) (n * d),
    abs_sub (a + b) (n * c), abs_add_le a b]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Two values of a field of polynomial growth have a scalar product of polynomial growth. -/
theorem abs_dotProduct_le_mul_pow_mul_pow_of_abs_le_pow [Fintype K] {X : E → K → ℝ} {L_X : ℝ}
    {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X) (x y : E) :
    |X x ⬝ᵥ X y| ≤ (Fintype.card K : ℝ) * L_X ^ 2 * (1 + ‖x‖) ^ n_X * (1 + ‖y‖) ^ n_X :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ =>
    abs_mul_le_mul_of_abs_le (hXb k x) (hXb k y)).trans_eq
      (by rw [Finset.card_univ, nsmul_eq_mul]; ring))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Centered linear forms with polynomially bounded coefficients have a polynomially bounded
covariance. -/
theorem abs_dotProduct_sub_dotProduct_le_of_abs_le_pow [Fintype K] {X : E → K → ℝ}
    {Y : K → ℝ} {L_X : ℝ} {n_X : ℕ}
    (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X) (c_ξ : ℝ) (x y : E) :
    |X x ⬝ᵥ X y - Y ⬝ᵥ Y| ≤
      ((∑ _k : K, |L_X| ^ 2) + (∑ k : K, Y k ^ 2) + c_ξ ^ 2) *
        (1 + ‖x‖) ^ n_X * (1 + ‖y‖) ^ n_X := by
  set C_Y : ℝ := ∑ k : K, Y k ^ 2
  set C_cov_bd : ℝ := (∑ _k : K, |L_X| ^ 2) + C_Y + c_ξ ^ 2
  have hdotX : |X x ⬝ᵥ X y| ≤ (∑ _k : K, |L_X| ^ 2) * (1 + ‖x‖) ^ n_X * (1 + ‖y‖) ^ n_X := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq_abs] using
      abs_dotProduct_le_mul_pow_mul_pow_of_abs_le_pow hXb x y
  have hdotY : |Y ⬝ᵥ Y| ≤ C_Y * (1 + ‖x‖) ^ n_X * (1 + ‖y‖) ^ n_X := by
    have hYY : Y ⬝ᵥ Y = C_Y := by
      dsimp only [dotProduct, C_Y]; exact Finset.sum_congr rfl fun _ _ => (sq _).symm
    have hY0 : 0 ≤ C_Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hYY, abs_of_nonneg hY0]
    have hx1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ n_X := one_le_pow₀ (by linarith [norm_nonneg x])
    have hy1 : (1 : ℝ) ≤ (1 + ‖y‖) ^ n_X := one_le_pow₀ (by linarith [norm_nonneg y])
    calc C_Y = C_Y * 1 * 1 := by ring
      _ ≤ C_Y * (1 + ‖x‖) ^ n_X * (1 + ‖y‖) ^ n_X :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx1 hY0) hy1 zero_le_one (by positivity)
  refine (abs_sub _ _).trans ((add_le_add hdotX hdotY).trans ?_)
  have hxy_nn : 0 ≤ (1 + ‖x‖) ^ n_X * (1 + ‖y‖) ^ n_X := by positivity
  have hsub : (∑ _k : K, |L_X| ^ 2) + C_Y ≤ C_cov_bd := by
    dsimp only [C_cov_bd]; linarith [sq_nonneg c_ξ]
  calc _ = ((∑ _k : K, |L_X| ^ 2) + C_Y) * ((1 + ‖x‖) ^ n_X * (1 + ‖y‖) ^ n_X) := by ring
    _ ≤ C_cov_bd * ((1 + ‖x‖) ^ n_X * (1 + ‖y‖) ^ n_X) :=
        mul_le_mul_of_nonneg_right hsub hxy_nn
    _ = C_cov_bd * (1 + ‖x‖) ^ n_X * (1 + ‖y‖) ^ n_X := by ring

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The covariance of two replicas in terms of the norms of all replicas. -/
theorem abs_covariance_le_mul_prod [Fintype K] {ι : Type*} [Fintype ι] {X : E → K → ℝ}
    {Y : K → ℝ} {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X) (c_ξ : ℝ)
    (σ : ι → E × ℝ) (a b : ι) :
    |X (σ a).1 ⬝ᵥ X (σ b).1 - Y ⬝ᵥ Y| ≤
      ((∑ _k : K, |L_X| ^ 2) + (∑ k : K, Y k ^ 2) + c_ξ ^ 2) *
        ∏ o, (1 + ‖σ o‖) ^ (2 * n_X) := by
  have h (o : ι) : |(1 + ‖(σ o).1‖) ^ n_X| ≤ 1 * ∏ o, (1 + ‖σ o‖) ^ n_X := by
    rw [one_mul, abs_of_nonneg (by positivity)]
    exact (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_fst_le (σ o)) 1) _).trans
      (one_add_norm_pow_le_prod σ n_X o)
  have h2 := (le_abs_self _).trans (abs_mul_le_mul_prod_one_add_norm_pow (h a) (h b))
  rw [one_mul, one_mul, ← two_mul] at h2
  refine (abs_dotProduct_sub_dotProduct_le_of_abs_le_pow hXb c_ξ _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The variance of one replica in terms of the norms of all replicas. -/
theorem abs_variance_le_mul_prod [Fintype K] {ι : Type*} [Fintype ι] {X : E → K → ℝ}
    {Y : K → ℝ} {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X) (c_ξ : ℝ)
    (σ : ι → E × ℝ) (a : ι) :
    |X (σ a).1 ⬝ᵥ X (σ a).1 - (Y ⬝ᵥ Y + c_ξ ^ 2)| ≤
      ((∑ _k : K, |L_X| ^ 2) + (∑ k : K, Y k ^ 2) + c_ξ ^ 2) *
        ∏ o, (1 + ‖σ o‖) ^ (2 * n_X) := by
  have h1 : (1 : ℝ) ≤ ∏ o, (1 + ‖σ o‖) ^ (2 * n_X) :=
    Finset.one_le_prod₀ fun o _ => one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  rw [← sub_sub]
  refine (abs_sub _ _).trans ((add_le_add (abs_covariance_le_mul_prod (Y := Y) hXb 0 σ a a)
    ((abs_of_nonneg (sq_nonneg c_ξ)).trans_le
      (le_mul_of_one_le_right (sq_nonneg _) h1))).trans_eq ?_)
  ring

/-- The combination of the six covariance groups is integrable, with the expected integral. -/
private theorem integrable_and_integral_half_mul_covariance_groups [Fintype R] [DecidableEq R]
    {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω} {D F F' : R → Ω → ℝ} {O : R → R → Ω → ℝ}
    {D' Q : Ω → ℝ} (hD : ∀ i, Integrable (D i) P₀)
    (hO : ∀ i, ∀ j ∈ Finset.univ.erase i, Integrable (O i j) P₀) (hF : ∀ i, Integrable (F i) P₀)
    (hD' : Integrable D' P₀) (hF' : ∀ j, Integrable (F' j) P₀) (hQ : Integrable Q P₀) (n : ℝ) :
    Integrable (fun ω => 1 / 2 * (∑ i, D i ω + ∑ i, ∑ j ∈ Finset.univ.erase i, O i j ω -
        n * ∑ i, F i ω - n * D' ω - n * ∑ j, F' j ω + n * (n + 1) * Q ω)) P₀ ∧
    ∫ ω, 1 / 2 * (∑ i, D i ω + ∑ i, ∑ j ∈ Finset.univ.erase i, O i j ω -
        n * ∑ i, F i ω - n * D' ω - n * ∑ j, F' j ω + n * (n + 1) * Q ω) ∂P₀ =
      1 / 2 * (∑ i, ∫ ω, D i ω ∂P₀ + ∑ i, ∑ j ∈ Finset.univ.erase i, ∫ ω, O i j ω ∂P₀ -
        n * ∑ i, ∫ ω, F i ω ∂P₀ - n * ∫ ω, D' ω ∂P₀ - n * ∑ j, ∫ ω, F' j ω ∂P₀ +
        n * (n + 1) * ∫ ω, Q ω ∂P₀) := by
  have i1 := integrable_finsetSum Finset.univ fun i _ => hD i
  have i2' (i : R) := integrable_finsetSum (Finset.univ.erase i) (hO i)
  have i2 := integrable_finsetSum Finset.univ fun i _ => i2' i
  have i3 := (integrable_finsetSum Finset.univ fun i _ => hF i).const_mul n
  have i4 := hD'.const_mul n
  have i5 := (integrable_finsetSum Finset.univ fun i _ => hF' i).const_mul n
  refine ⟨(((((i1.add i2).sub i3).sub i4).sub i5).add (hQ.const_mul _)).const_mul _, ?_⟩
  rw [integral_const_mul]
  refine congrArg _ ((integral_add ((((i1.add i2).sub i3).sub i4).sub i5) (hQ.const_mul _)).trans
    (congrArg₂ _ ((integral_sub (((i1.add i2).sub i3).sub i4) i5).trans (congrArg₂ _
      ((integral_sub ((i1.add i2).sub i3) i4).trans (congrArg₂ _ ((integral_sub (i1.add i2)
        i3).trans (congrArg₂ _ ((integral_add i1 i2).trans (congrArg₂ _
          (integral_finsetSum _ fun i _ => hD i) ((integral_finsetSum _ fun i _ => i2' i).trans
            (Finset.sum_congr rfl fun i _ => integral_finsetSum _ (hO i)))))
        ((integral_const_mul ..).trans (congrArg _ (integral_finsetSum _ fun i _ => hF i)))))
      (integral_const_mul ..)))
      ((integral_const_mul ..).trans (congrArg _ (integral_finsetSum _ fun i _ => hF' i)))))
    (integral_const_mul ..)))

section SqrtPath

variable [Fintype K] [Fintype R] [DecidableEq R] {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
  {κ : ℝ} (hκ : 0 < κ)
  -- a fixed confined energy
  {b₀ : ℝ} {e₀ : E → ℝ} (he₀m : Measurable e₀) (he₀_conf : ∀ x, e₀ x ≤ b₀ * ‖x‖ - κ * ‖x‖ ^ 2)
  -- a random confined energy
  {B₀ c₀ : Ω → ℝ} (hB₀ : ∀ ω, 0 ≤ B₀ ω)
  (hmom : ∀ deg : ℕ, Integrable (fun ω => (1 + B₀ ω + c₀ ω) ^ deg) P₀)
  {E₀ : Ω → E → ℝ} (hE₀m : Measurable fun p : Ω × E => E₀ p.1 p.2)
  (hE₀_conf : ∀ ω x, E₀ ω x ≤ B₀ ω * ‖x‖ - κ * ‖x‖ ^ 2)
  (hE₀_low : ∀ ω x, ‖x‖ ≤ 1 → -c₀ ω ≤ E₀ ω x)
  -- the coefficients of the field, the potential, the factors and the observable
  (X : E → K → ℝ) (Y : K → ℝ) (hXm : ∀ k, Measurable fun x => X x k)
  {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
  (horth : ∀ x, X x ⬝ᵥ Y = 0) (c_ξ : ℝ)
  {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u)) (hu0 : ∀ x, u x ≤ 0)
  {D₁ D₂ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
  (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
  (hψ₂d : ∀ r, Differentiable ℝ (deriv (ψ r)))
  {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
  (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂)
  {f : (R → E) → ℝ} (hf : Measurable f) {C_f : ℝ} {m_f : ℕ}
  (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f)
  {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1)

/-- The law of the shared Gaussian vector `w`. -/
local notation "γK" => Measure.pi fun _ : K => gaussianReal 0 1

/-- The field `√v (X x ⬝ᵥ w) + √(1 - v) (Y ⬝ᵥ w + c_ξ ξ)` at the state `p = (x, ξ)`. -/
local notation "S[" v ", " w ", " p "]" =>
  Real.sqrt v * (X (Prod.fst p) ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c_ξ * Prod.snd p)

/-- The derivative of the field in `v`. -/
local notation "S'[" v ", " w ", " p "]" => 1 / (2 * Real.sqrt v) * (X (Prod.fst p) ⬝ᵥ w) +
  -(1 / (2 * Real.sqrt (1 - v))) * (Y ⬝ᵥ w + c_ξ * Prod.snd p)

/-- The Gibbs law of one replica for the energy `e x + u (S[v, w, (x, ξ)])`. -/
local notation "ν[" e ", " v ", " w "]" =>
  Measure.tilted (μ.prod (gaussianReal 0 1)) fun p : E × ℝ => e (Prod.fst p) + u (S[v, w, p])

/-- Twice the covariance of `S'` of one replica and `S` of another replica. -/
local notation "covOff[" x ", " y "]" => X x ⬝ᵥ X y - Y ⬝ᵥ Y

/-- Twice the covariance of `S'` and `S` of the same replica. -/
local notation "covDiag[" x "]" => X x ⬝ᵥ X x - (Y ⬝ᵥ Y + c_ξ ^ 2)

/-- The first derivative of `ψ r * exp u` relative to `exp u`. -/
local notation "ψ₁[" r ", " x "]" => deriv (ψ r) x + ψ r x * deriv u x

/-- The second derivative of `ψ r * exp u` relative to `exp u`. -/
local notation "ψ₂[" r ", " x "]" => deriv (deriv (ψ r)) x + 2 * deriv (ψ r) x * deriv u x +
  ψ r x * deriv (deriv u) x + ψ r x * deriv u x ^ 2

/-- The covariance group of one replica `i` of the observable. -/
local notation "group₁[" e ", " v ", " i "]" => ∫ w, ∫ σ : R → E × ℝ,
  f (fun r => Prod.fst (σ r)) * covDiag[Prod.fst (σ i)] *
    (ψ₂[i, S[v, w, σ i]] * ∏ r ∈ Finset.univ.erase i, ψ r (S[v, w, σ r]))
  ∂(Measure.pi fun _ : R => ν[e, v, w]) ∂γK

/-- The covariance group of two replicas `i ≠ j` of the observable. -/
local notation "group₂[" e ", " v ", " i ", " j "]" => ∫ w, ∫ σ : R → E × ℝ,
  f (fun r => Prod.fst (σ r)) * covOff[Prod.fst (σ i), Prod.fst (σ j)] *
    (ψ₁[i, S[v, w, σ i]] * ψ₁[j, S[v, w, σ j]] *
      ∏ r ∈ Finset.erase (Finset.univ.erase i) j, ψ r (S[v, w, σ r]))
  ∂(Measure.pi fun _ : R => ν[e, v, w]) ∂γK

/-- The covariance group of the replica `i` and a fresh replica. -/
local notation "group₃[" e ", " v ", " i "]" => ∫ w, ∫ σ : Option R → E × ℝ,
  f (fun r => Prod.fst (σ (some r))) * covOff[Prod.fst (σ (some i)), Prod.fst (σ none)] *
    (ψ₁[i, S[v, w, σ (some i)]] * ∏ r ∈ Finset.univ.erase i, ψ r (S[v, w, σ (some r)])) *
    deriv u (S[v, w, σ none])
  ∂(Measure.pi fun _ : Option R => ν[e, v, w]) ∂γK

/-- The covariance group of one fresh replica. -/
local notation "group₄[" e ", " v "]" => ∫ w, ∫ σ : Option R → E × ℝ,
  f (fun r => Prod.fst (σ (some r))) * covDiag[Prod.fst (σ none)] *
    (∏ r, ψ r (S[v, w, σ (some r)])) *
    (deriv (deriv u) (S[v, w, σ none]) + deriv u (S[v, w, σ none]) ^ 2)
  ∂(Measure.pi fun _ : Option R => ν[e, v, w]) ∂γK

/-- The covariance group of a fresh replica and the replica `j`. -/
local notation "group₅[" e ", " v ", " j "]" => ∫ w, ∫ σ : Option R → E × ℝ,
  f (fun r => Prod.fst (σ (some r))) * covOff[Prod.fst (σ none), Prod.fst (σ (some j))] *
    (ψ₁[j, S[v, w, σ (some j)]] * ∏ r ∈ Finset.univ.erase j, ψ r (S[v, w, σ (some r)])) *
    deriv u (S[v, w, σ none])
  ∂(Measure.pi fun _ : Option R => ν[e, v, w]) ∂γK

/-- The covariance group of two fresh replicas. -/
local notation "group₆[" e ", " v "]" => ∫ w, ∫ σ : Option (Option R) → E × ℝ,
  f (fun r => Prod.fst (σ (some (some r)))) * covOff[Prod.fst (σ none), Prod.fst (σ (some none))] *
    (∏ r, ψ r (S[v, w, σ (some (some r))])) *
    deriv u (S[v, w, σ none]) * deriv u (S[v, w, σ (some none)])
  ∂(Measure.pi fun _ : Option (Option R) => ν[e, v, w]) ∂γK

/-! ### A fixed confined energy -/

include hκ he₀m he₀_conf hXm hXb hu hu0 hD₁ in
/-- A lower bound for the partition functions along the path, uniformly in `v ∈ [0, 1]`. -/
private theorem exists_forall_exp_le_mul_integral_exp_sqrt_path :
    ∃ V : (K → ℝ) → ℝ, Measurable V ∧
      (∀ N n : ℕ, Integrable (fun w => V w ^ N * (1 + ∑ k, |w k|) ^ n) γK) ∧
      ∀ v ∈ Icc (0 : ℝ) 1, ∀ w, Real.exp 0 ≤ V w * ∫ p, Real.exp (u (S[v, w, p]))
        ∂((μ.prod (gaussianReal 0 1)).tilted fun p => e₀ p.1) := by
  obtain ⟨V, hVm, hVi, hV⟩ := exists_forall_exp_le_mul_integral_exp_tilted_prod_gaussianReal
    (K := K) μ hκ he₀m he₀_conf hu hu0 hD₁ (|L_X| * 2 ^ n_X + ∑ k, |Y k|) |c_ξ|
  refine ⟨V, hVm, hVi, fun v hv w => ?_⟩
  simp only [mul_dotProduct_add_mul_dotProduct_add]
  exact hV (fun k => ((hXm k).const_mul _).add_const _)
    (abs_sqrt_path_coeff_le_of_norm_le_one hXb Y hv.1 hv.2)
    ((abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _)
      (abs_sqrt_le_one (sub_le_self _ hv.1)))) w

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
include hXb hv₀ in
/-- Near `v₀ ∈ (0, 1)`, the velocity of the path is at most linear in `w` and grows polynomially in
the state. -/
private theorem exists_nhds_abs_sqrt_path_velocity_le :
    ∃ U ∈ 𝓝 v₀, U ⊆ Ioo 0 1 ∧ ∃ L : ℝ, ∀ v ∈ U, ∀ (w : K → ℝ) (p : E × ℝ),
      |S'[v, w, p]| ≤ L * (1 + ∑ k, |w k|) * (1 + ‖p‖) ^ (n_X + 1) := by
  obtain ⟨δ, h0, h1⟩ := exists_between (lt_min hv₀.1 (sub_pos.2 hv₀.2))
  obtain ⟨hδv, hδv'⟩ := lt_min_iff.1 h1
  refine ⟨Ioo δ (1 - δ), Ioo_mem_nhds hδv (by linarith), Ioo_subset_Ioo h0.le (by linarith), _,
    fun v hv w p => abs_mul_dotProduct_add_mul_dotProduct_add_le hXb Y
      (Real.abs_one_div_two_mul_sqrt_le h0 hv.1.le)
      ((abs_neg _).trans_le (Real.abs_one_div_two_mul_sqrt_le h0 (by linarith [hv.2]))) c_ξ w p⟩

include hκ he₀m he₀_conf hXm hXb hu hu0 hD₁ hψd hM₀ hM₁ hf hfb hv₀ in
/-- Differentiating in `v ∈ (0, 1)` under the shared standard Gaussian vector for a confined
extended replica Gibbs state: the derivative of a quenched average of a product of functions of a
moving field, for the confined base law of the replicas. -/
private theorem hasDerivAt_integral_w_pi_tilted_prod_gaussianReal_sqrt :
    HasDerivAt
      (fun v => ∫ w, ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * ∏ r, ψ r (S[v, w, σ r])
        ∂(Measure.pi fun _ : R => ν[e₀, v, w]) ∂γK)
      ((∑ i : R, ∫ w, ∫ σ : R → E × ℝ,
          f (fun r => (σ r).1) * S'[v₀, w, σ i] *
            (ψ₁[i, S[v₀, w, σ i]] * ∏ r ∈ Finset.univ.erase i, ψ r (S[v₀, w, σ r]))
          ∂(Measure.pi fun _ : R => ν[e₀, v₀, w]) ∂γK) -
        (Fintype.card R : ℝ) * ∫ w, ∫ σ : Option R → E × ℝ,
          f (fun r => (σ (some r)).1) * S'[v₀, w, σ none] *
            (∏ r, ψ r (S[v₀, w, σ (some r)])) * deriv u (S[v₀, w, σ none])
          ∂(Measure.pi fun _ : Option R => ν[e₀, v₀, w]) ∂γK) v₀ := by
  obtain ⟨hν₀, hν⟩ := tilted_prod_gaussianReal_add_eq_tilted_tilted μ hκ he₀m he₀_conf
  obtain ⟨U, hU, hU01, L, hL⟩ := exists_nhds_abs_sqrt_path_velocity_le X Y hXb c_ξ hv₀
  obtain ⟨V, hVm, hVi, hV⟩ := exists_forall_exp_le_mul_integral_exp_sqrt_path μ hκ he₀m he₀_conf
    X Y hXm hXb c_ξ hu hu0 hD₁
  set ν₀ : Measure (E × ℝ) := (μ.prod (gaussianReal 0 1)).tilted fun p => e₀ p.1
  have hfR := abs_comp_le_prod_of_injective hfb (g := Prod.fst (α := E) (β := ℝ)) norm_fst_le
    Function.injective_id
  have hpoly {G : (R → E × ℝ) → ℝ} (hG : Measurable G) {C : ℝ} {m : ℕ}
      (hGb : ∀ σ, |G σ| ≤ C * ∏ o, (1 + ‖σ o‖) ^ m) : Integrable G (Measure.pi fun _ => ν₀) :=
    integrable_pi_tilted_prod_gaussianReal_base_of_poly μ hκ he₀m he₀_conf hG hGb
  have hmom : Integrable (fun p : E × ℝ => (1 + ‖p‖) ^ (n_X + 1)) ν₀ :=
    integrable_tilted_prod_gaussianReal_base_of_poly μ hκ he₀m he₀_conf (by fun_prop) (C := 1)
      fun p => by rw [one_mul, abs_of_nonneg (by positivity)]
  have hF : Integrable (fun σ : R → E × ℝ => f fun r => (σ r).1) (Measure.pi fun _ => ν₀) :=
    hpoly (by fun_prop) hfR
  have hprod {G : (R → E × ℝ) → ℝ} (hG : Integrable G (Measure.pi fun _ => ν₀)) :=
    ((hVi (Fintype.card R + 1) 1).const_mul L).mul_prod hG
  have h := hasDerivAt_integral_integral_pi_tilted_mul_prod_comp_field (P := γK) (μ := ν₀) hU
    (S := fun v w p => S[v, w, p]) (S' := fun v w p => S'[v, w, p])
    (fun v _ => by fun_prop [dotProduct]) (fun v _ => by fun_prop [dotProduct])
    (fun w p v hv => (hasDerivAt_sqrt_mul_add_sqrt_one_sub_mul (hU01 hv).1.ne'
      (hU01 hv).2.ne _ _).congr_deriv (by ring))
    (fun w => hmom.const_mul _) hL hu hu0 hD₁ hVm
    (fun v hv => hV v (Ioo_subset_Icc_self (hU01 hv)))
    (by simpa only [pow_zero, mul_one] using hVi (Fintype.card R + 1) 0) hψd hM₀ hM₁ hF
    (fun i => (hprod (hpoly (G := fun σ => |f fun r => (σ r).1| * (1 + ‖σ i‖) ^ (n_X + 1))
      (by fun_prop) fun σ => abs_mul_le_mul_prod_one_add_norm_pow
        ((abs_abs _).trans_le (hfR σ)) (((abs_of_nonneg (by positivity)).trans_le
          (one_add_norm_pow_le_prod σ (n_X + 1) i)).trans_eq (one_mul _).symm))).congr
      (ae_of_all _ fun p => by ring))
    ((hprod (hF.abs.mul_const (∫ p, (1 + ‖p‖) ^ (n_X + 1) ∂ν₀))).congr (ae_of_all _ fun p => by
      beta_reduce
      rw [integral_const_mul]
      ring))
  simpa only [← hν] using h

include hκ he₀m he₀_conf hXm hXb horth hu hu0 hD₁ hψd hM₀ hM₁ hf hfb hv₀ in
/-- **Integration by parts for the velocity of the square-root path.** At `v ∈ (0, 1)` the field is
`S = √v (X ⬝ᵥ w) + √(1 - v) (Y ⬝ᵥ w + c_ξ ξ)`, and `S'` is its derivative in `v`.
For `X ⬝ᵥ Y = 0` the covariance of `S'` of one replica and `S` of another one is
`(X x ⬝ᵥ X y - Y ⬝ᵥ Y) / 2`, and for the same replica it is
`(X x ⬝ᵥ X x - Y ⬝ᵥ Y - c_ξ ^ 2) / 2`. -/
theorem integral_sqrt_path_velocity_mul_prod_pi_tilted (i : R) :
    ∫ w, ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * S'[v₀, w, σ i] * ∏ r, ψ r (S[v₀, w, σ r])
        ∂(Measure.pi fun _ : R => ν[e₀, v₀, w]) ∂γK =
      1 / 2 * (∫ w, ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * covDiag[(σ i).1] *
          (ψ₁[i, S[v₀, w, σ i]] * ∏ r ∈ Finset.univ.erase i, ψ r (S[v₀, w, σ r]))
          ∂(Measure.pi fun _ : R => ν[e₀, v₀, w]) ∂γK +
        ∑ j ∈ Finset.univ.erase i, ∫ w, ∫ σ : R → E × ℝ,
          f (fun r => (σ r).1) * covOff[(σ i).1, (σ j).1] *
            (ψ₁[j, S[v₀, w, σ j]] * ∏ r ∈ Finset.univ.erase j, ψ r (S[v₀, w, σ r]))
          ∂(Measure.pi fun _ : R => ν[e₀, v₀, w]) ∂γK -
        (Fintype.card R : ℝ) * ∫ w, ∫ σ : Option R → E × ℝ,
          f (fun r => (σ (some r)).1) * covOff[(σ (some i)).1, (σ none).1] *
            (∏ r, ψ r (S[v₀, w, σ (some r)])) * deriv u (S[v₀, w, σ none])
          ∂(Measure.pi fun _ : Option R => ν[e₀, v₀, w]) ∂γK) := by
  have h := stein_pi_tilted_prod_gaussianReal μ hκ he₀m he₀_conf
    (fun x k => Real.sqrt v₀ * X x k + Real.sqrt (1 - v₀) * Y k)
    (fun x k => 1 / (2 * Real.sqrt v₀) * X x k + -(1 / (2 * Real.sqrt (1 - v₀))) * Y k)
    (fun k => ((hXm k).const_mul _).add_const _) (fun k => ((hXm k).const_mul _).add_const _)
    (abs_mul_add_mul_le_mul_one_add_norm_pow hXb Y le_rfl le_rfl)
    (abs_mul_add_mul_le_mul_one_add_norm_pow hXb Y le_rfl le_rfl) (Real.sqrt (1 - v₀) * c_ξ)
    (-(1 / (2 * Real.sqrt (1 - v₀))) * c_ξ) hu hu0 hD₁ ψ hψd hM₀ hM₁ hf hfb i
  have hdiag (x : E) : 1 / 2 * (X x ⬝ᵥ X x - Y ⬝ᵥ Y) +
      -(1 / (2 * Real.sqrt (1 - v₀))) * c_ξ * (Real.sqrt (1 - v₀) * c_ξ) =
        1 / 2 * covDiag[x] := by
    have := (Real.sqrt_pos.2 (sub_pos.2 hv₀.2)).ne'
    field_simp
    ring
  simp only [← mul_dotProduct_add_mul_dotProduct_add,
    fun x y => dotProduct_sqrt_path_deriv (horth x) (horth y) hv₀] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  simp only [↓reduceIte, hdiag] at h
  refine h.trans ?_
  have hc {ι : Type _} [Fintype ι] {G H : (K → ℝ) → (ι → E × ℝ) → ℝ}
      (hGH : ∀ w σ, G w σ = 1 / 2 * H w σ) :
      ∫ w, ∫ σ, G w σ ∂(Measure.pi fun _ : ι => ν[e₀, v₀, w]) ∂γK =
        1 / 2 * ∫ w, ∫ σ, H w σ ∂(Measure.pi fun _ : ι => ν[e₀, v₀, w]) ∂γK := by
    simp_rw [hGH, integral_const_mul]
  rw [mul_sub, mul_add, Finset.mul_sum, mul_left_comm (1 / 2 : ℝ) (Fintype.card R : ℝ)]
  refine congrArg₂ _ (congrArg₂ _ (hc fun w σ => by ring) (Finset.sum_congr rfl fun j hj =>
    hc fun w σ => ?_)) (congrArg _ (hc fun w σ => by ring))
  rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  ring

include hκ he₀m he₀_conf hXm hXb horth hu hu₂ hu0 hD₁ hD₂ hψd hψ₂d hM₀ hM₁ hM₂ hf hfb hv₀ in
/-- Integration by parts for the velocity of a replica `i` of the observable, after a derivative on
the factor `ψ i`. -/
private theorem integral_sqrt_path_velocity_mul_tiltedDeriv (i : R) :
    ∫ w, ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * S'[v₀, w, σ i] *
        (ψ₁[i, S[v₀, w, σ i]] * ∏ r ∈ Finset.univ.erase i, ψ r (S[v₀, w, σ r]))
        ∂(Measure.pi fun _ : R => ν[e₀, v₀, w]) ∂γK =
      1 / 2 * (group₁[e₀, v₀, i] + ∑ j ∈ Finset.univ.erase i, group₂[e₀, v₀, i, j] -
        (Fintype.card R : ℝ) * group₃[e₀, v₀, i]) := by
  obtain ⟨B, hB1, hψB, hψ'B, hu'B, -, hψdB, hψddB, -⟩ :=
    exists_one_le_abs_tiltedDeriv_le hM₀ hM₁ hM₂ hD₁ hD₂
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  set g : ℝ → ℝ := fun x => ψ₁[i, x] with hg
  have hg' (x) : deriv g x = ψ₂[i, x] - g x * deriv u x := by
    refine ((hψ₂d i x).hasDerivAt.add
      ((hψd i x).hasDerivAt.mul (hu₂ x).hasDerivAt)).deriv.trans ?_
    simp only [hg]
    ring
  -- the factors `ψ` with `ψ i` replaced by `g`
  have hself : Function.update ψ i g i = g := Function.update_self ..
  have hprod (s : Finset R) (x : R → ℝ) :
      ∏ r ∈ s.erase i, Function.update ψ i g r (x r) = ∏ r ∈ s.erase i, ψ r (x r) :=
    Finset.prod_erase_apply_update s (fun r φ => φ (x r)) ψ g
  have hprod' {s : Finset R} (hi : i ∈ s) (x : R → ℝ) :
      ∏ r ∈ s, Function.update ψ i g r (x r) = g (x i) * ∏ r ∈ s.erase i, ψ r (x r) :=
    Finset.prod_apply_update hi (fun r φ => φ (x r)) ψ g
  have h := integral_sqrt_path_velocity_mul_prod_pi_tilted μ hκ he₀m he₀_conf X Y hXm
    hXb horth c_ξ hu hu0 hD₁ (Function.update ψ i g)
    ((Function.forall_update_iff ψ fun _ g => Differentiable ℝ g).2
      ⟨(hψ₂d i).add ((hψd i).mul hu₂), fun r _ => hψd r⟩)
    ((Function.forall_update_iff ψ fun _ g => ∀ x, |g x| ≤ B).2 ⟨hψdB i, fun r _ => hψB r⟩)
    (M₁ := B + B * B) ((Function.forall_update_iff ψ fun _ g => ∀ x, |deriv g x| ≤ B + B * B).2
      ⟨fun x => by
        rw [hg']
        exact (abs_sub _ _).trans
          (add_le_add (hψddB i x) (abs_mul_le_mul_of_abs_le (hψdB i x) (hu'B x))),
        fun r _ x => (hψ'B r x).trans (le_add_of_nonneg_right (mul_nonneg hB0 hB0))⟩) hf hfb hv₀ i
  simp only [hprod' (Finset.mem_univ i), hprod, hself, hg', sub_add_cancel] at h
  refine h.trans (congrArg _ (congrArg₂ _ (congrArg _ (Finset.sum_congr rfl fun j hj => ?_)) rfl))
  have hji := Finset.ne_of_mem_erase hj
  simp only [Function.update_of_ne hji,
    hprod' (Finset.mem_erase.2 ⟨hji.symm, Finset.mem_univ i⟩), Finset.erase_right_comm (a := j)]
  refine integral_congr_ae (ae_of_all _ fun w => integral_congr_ae (ae_of_all _ fun σ => ?_))
  ring

include hκ he₀m he₀_conf hXm hXb horth hu hu₂ hu0 hD₁ hD₂ hψd hM₀ hM₁ hf hfb hv₀ in
/-- Integration by parts for the velocity of the fresh replica from the normalization. -/
private theorem integral_sqrt_path_velocity_none_mul_prod :
    ∫ w, ∫ σ : Option R → E × ℝ, f (fun r => (σ (some r)).1) * S'[v₀, w, σ none] *
        (∏ r, ψ r (S[v₀, w, σ (some r)])) * deriv u (S[v₀, w, σ none])
        ∂(Measure.pi fun _ : Option R => ν[e₀, v₀, w]) ∂γK =
      1 / 2 * (group₄[e₀, v₀] + ∑ j, group₅[e₀, v₀, j] -
        ((Fintype.card R : ℝ) + 1) * group₆[e₀, v₀]) := by
  have h := integral_sqrt_path_velocity_mul_prod_pi_tilted (R := Option R) μ hκ he₀m he₀_conf
    X Y hXm hXb horth c_ξ hu hu0 hD₁ (fun o => o.elim (deriv u) ψ) (Option.rec hu₂ hψd)
    (M₀ := max D₁ M₀) (M₁ := max D₂ M₁)
    (Option.rec (fun x => (hD₁ x).trans (le_max_left _ _))
      fun r x => (hM₀ r x).trans (le_max_right _ _))
    (Option.rec (fun x => (hD₂ x).trans (le_max_left _ _))
      fun r x => (hM₁ r x).trans (le_max_right _ _)) (f := fun a => f fun r => a (some r))
    (hf.comp (measurable_pi_iff.2 fun r => measurable_pi_apply (some r)))
    (abs_comp_some_le_prod fun b => (hfb b).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (Finset.prod_nonneg fun _ _ => by positivity))) hv₀ none
  simp only [univ_option, Finset.insertNone_erase_none, Finset.sum_map,
    Function.Embedding.some_apply, Finset.prod_map, Finset.insertNone_erase_some,
    Finset.prod_insertNone, Option.elim_none, Option.elim_some, Fintype.card_option,
    Nat.cast_add, Nat.cast_one] at h
  have hc {ι : Type _} [Fintype ι] {G H : (K → ℝ) → (ι → E × ℝ) → ℝ} (hGH : ∀ w σ, G w σ = H w σ) :
      ∫ w, ∫ σ, G w σ ∂(Measure.pi fun _ : ι => ν[e₀, v₀, w]) ∂γK =
        ∫ w, ∫ σ, H w σ ∂(Measure.pi fun _ : ι => ν[e₀, v₀, w]) ∂γK := by
    simp_rw [hGH]
  refine ((hc fun w σ => ?_).trans h).trans (congrArg _ (congrArg₂ _ (congrArg₂ _
    (hc fun w σ => ?_) (Finset.sum_congr rfl fun j _ => hc fun w σ => ?_))
      (congrArg _ (hc fun w σ => ?_))))
  · ring
  · ring
  · ring
  · rw [dotProduct_comm (X (σ (some none)).1) (X (σ none).1)]
    ring

include hκ he₀m he₀_conf hXm hXb horth hu hu₂ hu0 hD₁ hD₂ hψd hψ₂d hM₀ hM₁ hM₂ hf hfb hv₀ in
/-- **Derivative in `v ∈ (0, 1)` and Gaussian integration by parts at a fixed confined energy.** The
derivative of `v ↦ ∫ w, ⟨f(σ.1) ∏_r ψ_r(S_v(w, σ_r))⟩` is a combination of six covariance groups:
one or two replicas of the observable, one of them and a fresh replica (twice), and one or two fresh
replicas. -/
theorem hasDerivAt_integral_pi_tilted_prod_gaussianReal_sqrt :
    HasDerivAt
      (fun v => ∫ w, ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * ∏ r, ψ r (S[v, w, σ r])
        ∂(Measure.pi fun _ : R => ν[e₀, v, w]) ∂γK)
      (1 / 2 * (∑ i, group₁[e₀, v₀, i] +
        ∑ i, ∑ j ∈ Finset.univ.erase i, group₂[e₀, v₀, i, j] -
        (Fintype.card R : ℝ) * ∑ i, group₃[e₀, v₀, i] -
        (Fintype.card R : ℝ) * group₄[e₀, v₀] -
        (Fintype.card R : ℝ) * ∑ j, group₅[e₀, v₀, j] +
        (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) * group₆[e₀, v₀])) v₀ :=
  (hasDerivAt_integral_w_pi_tilted_prod_gaussianReal_sqrt μ hκ he₀m he₀_conf X Y hXm hXb
    c_ξ hu hu0 hD₁ ψ hψd hM₀ hM₁ hf hfb hv₀).congr_deriv (sum_sub_mul_eq_half_mul
      (integral_sqrt_path_velocity_mul_tiltedDeriv μ hκ he₀m he₀_conf X Y hXm hXb horth c_ξ hu hu₂
        hu0 hD₁ hD₂ ψ hψd hψ₂d hM₀ hM₁ hM₂ hf hfb hv₀)
      (integral_sqrt_path_velocity_none_mul_prod μ hκ he₀m he₀_conf X Y hXm hXb horth c_ξ hu hu₂
        hu0 hD₁ hD₂ ψ hψd hM₀ hM₁ hf hfb hv₀))

/-! ### A random confined energy -/

include hκ hB₀ hE₀m hE₀_conf hE₀_low hXm hXb hu hu0 hD₁ in
/-- **Uniform bound along the square-root path.** There is one function `W` of the Gaussian vector
`w`, integrable with every polynomial weight, such that, for every `v ∈ [0, 1]` and every observable
`|G w σ| ≤ C_G ∏ᵢ (1 + ‖σᵢ‖)^m`, the Gibbs average of `G w` is jointly measurable in the old
disorder `ω` and in `w`, and is at most `C_G (1 + B₀ ω + c₀ ω)^{m |ι|} W w`. -/
theorem exists_forall_abs_integral_pi_tilted_prod_gaussianReal_sqrt_le {ι : Type*} [Fintype ι]
    (m : ℕ) :
    ∃ W : (K → ℝ) → ℝ, (∀ w, 0 ≤ W w) ∧
      (∀ n : ℕ, Integrable (fun w => (1 + ∑ k, |w k|) ^ n * W w) γK) ∧
      ∀ {v : ℝ}, 0 ≤ v → v ≤ 1 → ∀ {G : (K → ℝ) → (ι → E × ℝ) → ℝ},
      Measurable (fun p : (K → ℝ) × (ι → E × ℝ) => G p.1 p.2) →
      ∀ {C_G : ℝ}, 0 ≤ C_G → (∀ w σ, |G w σ| ≤ C_G * ∏ o, (1 + ‖σ o‖) ^ m) →
      Measurable (fun p : Ω × (K → ℝ) => ∫ σ : ι → E × ℝ, G p.2 σ
        ∂(Measure.pi fun _ : ι => ν[E₀ p.1, v, p.2])) ∧
      ∀ ω w, |∫ σ : ι → E × ℝ, G w σ ∂(Measure.pi fun _ : ι => ν[E₀ ω, v, w])| ≤
        C_G * (1 + B₀ ω + c₀ ω) ^ (m * Fintype.card ι) * W w := by
  have hum : Measurable u := hu.continuous.measurable
  have hc₀ (ω : Ω) : 0 ≤ c₀ ω := nonneg_of_confining_of_neg_le (hE₀_conf ω) (hE₀_low ω)
  set s_A : ℝ := |L_X| * 2 ^ n_X + ∑ k : K, |Y k|
  have hs_A : 0 ≤ s_A := by positivity
  obtain ⟨A_m, hAm0, hIm⟩ :=
    exists_integrable_and_abs_le_integral_pi_tilted_prod_gaussianReal (K := K) (ι := ι) μ hκ m
  let W₀ (w : K → ℝ) : ℝ := 1 + |u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_ξ|) + 1 / 2
  refine ⟨fun w => A_m ^ Fintype.card ι * W₀ w ^ (m * Fintype.card ι),
    fun w => by dsimp only [W₀]; positivity, fun n => ?_,
    fun {v} hv0 hv1 {G} hGm {C_G} hCG0 hGb => ⟨?_, fun ω w => ?_⟩⟩
  · -- both factors are powers of `1 + ∑ |w k|` up to a constant
    refine ((integrable_const_add_mul_sum_abs_pow_pi_gaussianReal 1 1
      (n + m * Fintype.card ι)).const_mul (A_m ^ Fintype.card ι *
        (1 + |u 0| + |D₁| * (s_A + |c_ξ|) + 1 / 2) ^ (m * Fintype.card ι))).mono'
      (by fun_prop) (ae_of_all _ fun w => ?_)
    have hs : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hW₀ : W₀ w ≤ (1 + |u 0| + |D₁| * (s_A + |c_ξ|) + 1 / 2) * (1 + ∑ k, |w k|) := by
      have h1 : 0 ≤ (1 + |u 0| + |D₁| * |c_ξ| + 1 / 2) * ∑ k, |w k| := by positivity
      have h2 : 0 ≤ |D₁| * s_A := by positivity
      dsimp only [W₀]
      linarith only [h1, h2]
    have h0 : 0 ≤ W₀ w := by dsimp only [W₀]; positivity
    rw [Real.norm_of_nonneg (by positivity), one_mul, pow_add]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h0 hW₀ _) (by positivity)) (by positivity)).trans_eq ?_
    rw [mul_pow]
    ring
  · simp only [tilted_prod_gaussianReal_zero_one]
    exact measurable_integral_pi_tilted (μ := μ.prod (volume : Measure ℝ))
      (E := fun (p : Ω × (K → ℝ)) (q : E × ℝ) => E₀ p.1 q.1 + u (S[v, p.2, q]) - q.2 ^ 2 / 2)
      (G := fun p : Ω × (K → ℝ) => G p.2)
      (((hE₀m.comp (by fun_prop : Measurable fun q : (Ω × (K → ℝ)) × (E × ℝ) => (q.1.1, q.2.1))).add
        (hum.comp (by fun_prop [dotProduct]))).sub (by fun_prop))
      (hGm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  -- the path is a linear form in `(w, ξ)` with coefficients bounded uniformly in `v`
  have hc : |Real.sqrt (1 - v) * c_ξ| ≤ |c_ξ| := (abs_mul _ _).trans_le
    (mul_le_of_le_one_left (abs_nonneg _) (abs_sqrt_le_one (by linarith)))
  have h := (hIm (hB₀ ω) (hc₀ ω) hE₀m.of_uncurry_left (hE₀_conf ω) (hE₀_low ω)
    (fun x k => Real.sqrt v * X x k + Real.sqrt (1 - v) * Y k)
    (fun k => ((hXm k).const_mul _).add_const _) hs_A
    (abs_sqrt_path_coeff_le_of_norm_le_one hXb Y hv0 hv1) (Real.sqrt (1 - v) * c_ξ) hu hu0 hD₁ hGm
    hCG0 le_rfl fun w σ => by simpa only [zero_mul, add_zero] using hGb w σ).1 w
  simp only [zero_mul, add_zero, ← mul_dotProduct_add_mul_dotProduct_add] at h
  refine h.trans ?_
  have hbase : 1 + B₀ ω + (c₀ ω + (|u 0| + |D₁| * (s_A * (∑ k, |w k|) +
      |Real.sqrt (1 - v) * c_ξ|)) + 1 / 2) ≤ (1 + B₀ ω + c₀ ω) * W₀ w := by
    have hU : 0 ≤ |u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_ξ|) + 1 / 2 := by positivity
    dsimp only [W₀]
    nlinarith [mul_nonneg (add_nonneg (hB₀ ω) (hc₀ ω)) hU,
      mul_le_mul_of_nonneg_left hc (abs_nonneg D₁)]
  have hB := hB₀ ω
  have hc₀ω := hc₀ ω
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _)
    (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

include hκ hB₀ hmom hE₀m hE₀_conf hE₀_low hXm hXb hu hu0 hD₁ in
/-- Along the square-root path, the `w`- and replica-average of an observable of polynomial growth
is measurable, polynomially bounded and integrable in the old disorder. -/
theorem measurable_and_abs_le_integral_w_pi_tilted_prod_gaussianReal {ι : Type*} [Fintype ι]
    (m : ℕ) :
    ∃ C_dom : ℝ, 0 ≤ C_dom ∧ ∀ {v : ℝ}, 0 ≤ v → v ≤ 1 →
      ∀ {G : (K → ℝ) → (ι → E × ℝ) → ℝ},
      Measurable (fun p : (K → ℝ) × (ι → E × ℝ) => G p.1 p.2) →
      ∀ {C_G : ℝ}, 0 ≤ C_G → (∀ w σ, |G w σ| ≤ C_G * ∏ o, (1 + ‖σ o‖) ^ m) →
      Measurable (fun ω => ∫ w, ∫ σ, G w σ ∂(Measure.pi fun _ : ι => ν[E₀ ω, v, w]) ∂γK) ∧
        (∀ ω, |∫ w, ∫ σ, G w σ ∂(Measure.pi fun _ : ι => ν[E₀ ω, v, w]) ∂γK| ≤
          C_G * C_dom * (1 + B₀ ω + c₀ ω) ^ (m * Fintype.card ι)) ∧
        Integrable (fun ω => ∫ w, ∫ σ, G w σ
          ∂(Measure.pi fun _ : ι => ν[E₀ ω, v, w]) ∂γK) P₀ := by
  obtain ⟨W, hW0, hWi, hW⟩ := exists_forall_abs_integral_pi_tilted_prod_gaussianReal_sqrt_le
    (ι := ι) μ hκ hB₀ hE₀m hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ m
  refine ⟨∫ w, W w ∂γK, integral_nonneg hW0, fun {v} hv0 hv1 {G} hGm {C_G} hCG0 hGb => ?_⟩
  obtain ⟨hm, hb⟩ := hW hv0 hv1 hGm hCG0 hGb
  replace hWi : Integrable W γK := by simpa only [pow_zero, one_mul] using hWi 0
  have hJm := (hm.stronglyMeasurable.integral_prod_right' (ν := γK)).measurable
  have hJb (ω : Ω) : |∫ w, ∫ σ, G w σ ∂(Measure.pi fun _ : ι => ν[E₀ ω, v, w]) ∂γK| ≤
      C_G * (∫ w, W w ∂γK) * (1 + B₀ ω + c₀ ω) ^ (m * Fintype.card ι) := by
    refine (norm_integral_le_of_norm_le (hWi.const_mul _) (ae_of_all _ fun w =>
      (Real.norm_eq_abs _).trans_le (hb ω w))).trans_eq ?_
    rw [integral_const_mul]
    ring
  exact ⟨hJm, hJb, ((hmom _).const_mul _).mono' hJm.aestronglyMeasurable (ae_of_all _ hJb)⟩

omit [DecidableEq R] in
include hκ hB₀ hmom hE₀m hE₀_conf hE₀_low hXm hXb hu hu0 hD₁ hfb in
/-- **One bound for all covariance groups.** Let the replicas of the observable `f` be some of at
most `|R| + 2` replicas `ι`, and let `C` have polynomial growth. An integrand `|G| ≤ c |f| |C|` has
an average which is integrable in the disorder, and bounded uniformly in `v ∈ [0, 1]`. -/
private theorem exists_covariance_group_bound {ι : Type*} [Fintype ι] {e : R → ι}
    (he : Injective e) (hι : Fintype.card ι ≤ Fintype.card R + 2) {c L : ℝ} (hc : 0 ≤ c)
    (hL : 0 ≤ L) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ v ∈ Icc (0 : ℝ) 1, ∀ {C : (ι → E × ℝ) → ℝ}
      {G : (K → ℝ) → (ι → E × ℝ) → ℝ},
      (∀ σ, |C σ| ≤ L * ∏ o, (1 + ‖σ o‖) ^ m) →
      Measurable (fun p : (K → ℝ) × (ι → E × ℝ) => G p.1 p.2) →
      (∀ w σ, |G w σ| ≤ c * (|f fun r => (σ (e r)).1| * |C σ|)) →
      Integrable (fun ω => ∫ w, ∫ σ, G w σ
          ∂(Measure.pi fun _ : ι => ν[E₀ ω, v, w]) ∂γK) P₀ ∧
        ∀ ω, |∫ w, ∫ σ, G w σ ∂(Measure.pi fun _ : ι => ν[E₀ ω, v, w]) ∂γK| ≤
          (1 + B₀ ω + c₀ ω) ^ ((m_f + m) * (Fintype.card R + 2)) * D := by
  obtain ⟨D, hD, h⟩ := measurable_and_abs_le_integral_w_pi_tilted_prod_gaussianReal (ι := ι) μ P₀
    hκ hB₀ hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ (m_f + m)
  refine ⟨c * (|C_f| * L) * D, by positivity, fun v hv {C G} hC hGm hG => ?_⟩
  obtain ⟨-, hb, hi⟩ := h hv.1 hv.2 hGm (C_G := c * (|C_f| * L)) (by positivity) fun w σ => by
    refine (hG w σ).trans ?_
    rw [← abs_mul, mul_assoc c]
    exact mul_le_mul_of_nonneg_left (abs_mul_le_mul_prod_one_add_norm_pow
      (abs_comp_le_prod_of_injective hfb norm_fst_le he σ) (hC σ)) hc
  refine ⟨hi, fun ω => (hb ω).trans ?_⟩
  have hc₀ := nonneg_of_confining_of_neg_le (hE₀_conf ω) (hE₀_low ω)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [hB₀ ω])
    (Nat.mul_le_mul_left _ hι)) (by positivity)

include hκ hB₀ hmom hE₀m hE₀_conf hE₀_low hXm hXb hu hu0 hD₁ hD₂ hψd hM₀ hM₁ hM₂ hf hfb in
/-- The six covariance groups are integrable in the disorder, and are bounded uniformly in
`v ∈ [0, 1]`. -/
private theorem exists_forall_covariance_groups_bound :
    ∃ D N, ∀ v ∈ Icc (0 : ℝ) 1,
      (∀ i, Integrable (fun ω => group₁[E₀ ω, v, i]) P₀ ∧
        ∀ ω, |group₁[E₀ ω, v, i]| ≤ (1 + B₀ ω + c₀ ω) ^ N * D) ∧
      (∀ i, ∀ j ∈ Finset.univ.erase i, Integrable (fun ω => group₂[E₀ ω, v, i, j]) P₀ ∧
        ∀ ω, |group₂[E₀ ω, v, i, j]| ≤ (1 + B₀ ω + c₀ ω) ^ N * D) ∧
      (∀ i, Integrable (fun ω => group₃[E₀ ω, v, i]) P₀ ∧
        ∀ ω, |group₃[E₀ ω, v, i]| ≤ (1 + B₀ ω + c₀ ω) ^ N * D) ∧
      (Integrable (fun ω => group₄[E₀ ω, v]) P₀ ∧
        ∀ ω, |group₄[E₀ ω, v]| ≤ (1 + B₀ ω + c₀ ω) ^ N * D) ∧
      (∀ j, Integrable (fun ω => group₅[E₀ ω, v, j]) P₀ ∧
        ∀ ω, |group₅[E₀ ω, v, j]| ≤ (1 + B₀ ω + c₀ ω) ^ N * D) ∧
      Integrable (fun ω => group₆[E₀ ω, v]) P₀ ∧
        ∀ ω, |group₆[E₀ ω, v]| ≤ (1 + B₀ ω + c₀ ω) ^ N * D := by
  have hψm (r) : Measurable (ψ r) := (hψd r).continuous.measurable
  have hum' : Measurable (deriv u) := measurable_deriv u
  have hB : 0 ≤ (1 + |M₀| + |M₁| + |M₂| + |D₁| + |D₂|) ^ (Fintype.card R + 2) := by positivity
  have hL : 0 ≤ (∑ _k : K, |L_X| ^ 2) + (∑ k : K, Y k ^ 2) + c_ξ ^ 2 := by positivity
  have hP := abs_mul_mul_tiltedDeriv_prod_le hM₀ hM₁ hM₂ hD₁ hD₂ le_rfl
  have hbd {ι : Type _} [Fintype ι] {e : R → ι} (he : Injective e)
      (hι : Fintype.card ι ≤ Fintype.card R + 2) := exists_covariance_group_bound μ P₀ hκ hB₀ hmom
    hE₀m hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ hfb he hι hB hL (2 * n_X)
  obtain ⟨D, hD, h⟩ := hbd injective_id (Nat.le_add_right _ _)
  obtain ⟨D', hD', h'⟩ := hbd (Option.some_injective R) (by simp)
  obtain ⟨D'', hD'', h''⟩ := hbd ((Option.some_injective _).comp (Option.some_injective R))
    (by simp)
  have hp (ω : Ω) : 0 ≤ (1 + B₀ ω + c₀ ω) ^ ((m_f + 2 * n_X) * (Fintype.card R + 2)) :=
    pow_nonneg (by linarith [hB₀ ω, nonneg_of_confining_of_neg_le (hE₀_conf ω) (hE₀_low ω)]) _
  have hle {J : Ω → ℝ} {C : ℝ} (hC : C ≤ D + D' + D'') (hJ : Integrable J P₀ ∧ ∀ ω, |J ω| ≤
      (1 + B₀ ω + c₀ ω) ^ ((m_f + 2 * n_X) * (Fintype.card R + 2)) * C) := And.intro hJ.1
    fun ω => (hJ.2 ω).trans (mul_le_mul_of_nonneg_left hC (hp ω))
  have h1 : D ≤ D + D' + D'' := by linarith
  have h2 : D' ≤ D + D' + D'' := by linarith
  have h3 : D'' ≤ D + D' + D'' := by linarith
  exact ⟨D + D' + D'', _, fun v hv =>
    ⟨fun i => hle h1 (h v hv (fun σ => abs_variance_le_mul_prod hXb c_ξ σ i)
      (by fun_prop [dotProduct]) fun w σ => (hP _ _ fun r => S[v, w, σ r]).1 i),
    fun i j hj => hle h1 (h v hv (fun σ => abs_covariance_le_mul_prod hXb c_ξ σ i j)
      (by fun_prop [dotProduct]) fun w σ => (hP _ _ fun r => S[v, w, σ r]).2.1 i j hj),
    fun i => hle h2 (h' v hv (fun σ => abs_covariance_le_mul_prod hXb c_ξ σ (some i) none)
      (by fun_prop [dotProduct]) fun w σ => (hP _ _ fun r => S[v, w, σ (some r)]).2.2.1 i _),
    hle h2 (h' v hv (fun σ => abs_variance_le_mul_prod hXb c_ξ σ none)
      (by fun_prop [dotProduct]) fun w σ => (hP _ _ fun r => S[v, w, σ (some r)]).2.2.2.1 _),
    fun j => hle h2 (h' v hv (fun σ => abs_covariance_le_mul_prod hXb c_ξ σ none (some j))
      (by fun_prop [dotProduct]) fun w σ => (hP _ _ fun r => S[v, w, σ (some r)]).2.2.1 j _),
    hle h3 (h'' v hv (fun σ => abs_covariance_le_mul_prod hXb c_ξ σ none (some none))
      (by fun_prop [dotProduct]) fun w σ =>
        (hP _ _ fun r => S[v, w, σ (some (some r))]).2.2.2.2 _ _)⟩⟩

omit [DecidableEq R] in
include hκ hB₀ hmom hE₀m hE₀_conf hE₀_low hXm hXb hu hu0 hD₁ hψd hM₀ hf hfb in
/-- The averages of the observable are integrable in the disorder. -/
private theorem integrable_integral_w_pi_tilted_prod_gaussianReal_sqrt {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) :
    Integrable (fun ω => ∫ w, ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * ∏ r, ψ r (S[v, w, σ r])
      ∂(Measure.pi fun _ : R => ν[E₀ ω, v, w]) ∂γK) P₀ := by
  have hψm (r) : Measurable (ψ r) := (hψd r).continuous.measurable
  obtain ⟨_, -, h⟩ := measurable_and_abs_le_integral_w_pi_tilted_prod_gaussianReal (ι := R) μ P₀ hκ
    hB₀ hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ m_f
  exact (h hv.1 hv.2 (by fun_prop [dotProduct]) (C_G := |C_f| * |M₀| ^ Fintype.card R)
    (by positivity) fun w σ => (abs_mul_le_mul_of_abs_le
      (abs_comp_le_prod_of_injective hfb norm_fst_le Function.injective_id σ)
      (Finset.univ.abs_prod_le_pow_card fun r _ => (hM₀ r _).trans (le_abs_self _))).trans_eq
        (mul_right_comm _ _ _)).2.2

include hκ hB₀ hmom hE₀m hE₀_conf hE₀_low hXm hXb horth hu hu₂ hu0 hD₁ hD₂ hψd hψ₂d hM₀ hM₁ hM₂
  hf hfb hv₀ in
/-- **Disorder-averaged `v ∈ (0, 1)` derivative and Gaussian integration by parts** for a confined
extended replica Gibbs state over an arbitrary old-disorder space `(Ω, P₀)`. Suppose `E₀ ω` is
jointly measurable with confinement `E₀ ω x ≤ B₀ ω * ‖x‖ - κ * ‖x‖²` and unit-ball lower bound
`-c₀ ω ≤ E₀ ω x`, where `1 + B₀ + c₀ ∈ L^k(P₀)` for every `k : ℕ`. Then the quenched average
`v ↦ ∫ ω, ∫ w, ⟨f(σ.1) ∏_r ψ_r(S_v(w, σ_r))⟩ ∂γ_sh ∂P₀` is differentiable at `v₀ ∈ (0, 1)`, all
six covariance groups are `P₀`-integrable, and its derivative is `(1 / 2)` times their `P₀`-average.
This is the model-free engine for Talagrand's Lemma 3.2.8 and Theorem 3.2.14. -/
theorem hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt :
    (∀ i, Integrable (fun ω => group₁[E₀ ω, v₀, i]) P₀) ∧
      (∀ i, ∀ j ∈ Finset.univ.erase i, Integrable (fun ω => group₂[E₀ ω, v₀, i, j]) P₀) ∧
      (∀ i, Integrable (fun ω => group₃[E₀ ω, v₀, i]) P₀) ∧
      Integrable (fun ω => group₄[E₀ ω, v₀]) P₀ ∧
      (∀ j, Integrable (fun ω => group₅[E₀ ω, v₀, j]) P₀) ∧
      Integrable (fun ω => group₆[E₀ ω, v₀]) P₀ ∧
      HasDerivAt
        (fun v => ∫ ω, ∫ w, ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * ∏ r, ψ r (S[v, w, σ r])
          ∂(Measure.pi fun _ : R => ν[E₀ ω, v, w]) ∂γK ∂P₀)
        (1 / 2 * (∑ i, ∫ ω, group₁[E₀ ω, v₀, i] ∂P₀ +
          ∑ i, ∑ j ∈ Finset.univ.erase i, ∫ ω, group₂[E₀ ω, v₀, i, j] ∂P₀ -
          (Fintype.card R : ℝ) * ∑ i, ∫ ω, group₃[E₀ ω, v₀, i] ∂P₀ -
          (Fintype.card R : ℝ) * ∫ ω, group₄[E₀ ω, v₀] ∂P₀ -
          (Fintype.card R : ℝ) * ∑ j, ∫ ω, group₅[E₀ ω, v₀, j] ∂P₀ +
          (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) *
            ∫ ω, group₆[E₀ ω, v₀] ∂P₀)) v₀ := by
  obtain ⟨D, N, h⟩ := exists_forall_covariance_groups_bound μ P₀ hκ hB₀ hmom hE₀m hE₀_conf hE₀_low
    X Y hXm hXb c_ξ hu hu0 hD₁ hD₂ ψ hψd hM₀ hM₁ hM₂ hf hfb
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h v₀ (Ioo_subset_Icc_self hv₀)
  obtain ⟨hDi, hlin⟩ := integrable_and_integral_half_mul_covariance_groups (fun i => (h1 i).1)
    (fun i j hj => (h2 i j hj).1) (fun i => (h3 i).1) h4.1 (fun j => (h5 j).1) h6.1
    (Fintype.card R : ℝ)
  refine ⟨fun i => (h1 i).1, fun i j hj => (h2 i j hj).1, fun i => (h3 i).1, h4.1,
    fun j => (h5 j).1, h6.1, ?_⟩
  have hF {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) := integrable_integral_w_pi_tilted_prod_gaussianReal_sqrt
    μ P₀ hκ hB₀ hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ ψ hψd hM₀ hf hfb
      (Ioo_subset_Icc_self hv)
  have hW : Integrable (fun ω => ((Fintype.card R : ℝ) + 1) ^ 2 * (1 + B₀ ω + c₀ ω) ^ N *
      (∑ _i : R, D + ∑ i : R, ∑ _j ∈ Finset.univ.erase i, D + ∑ _i : R, D + D + ∑ _j : R, D + D))
      P₀ := ((hmom N).const_mul _).mul_const _
  have hnhds := Ioo_mem_nhds hv₀.1 hv₀.2
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds
    (eventually_of_mem hnhds fun v hv => (hF hv).aestronglyMeasurable) (hF hv₀)
    hDi.aestronglyMeasurable (ae_of_all _ fun ω v hv => ?_)
    hW (ae_of_all _ fun ω v hv => hasDerivAt_integral_pi_tilted_prod_gaussianReal_sqrt μ hκ
      (hE₀m.comp measurable_prodMk_left) (hE₀_conf ω) X Y hXm hXb horth c_ξ hu hu₂
      hu0 hD₁ hD₂ ψ hψd hψ₂d hM₀ hM₁ hM₂ hf hfb hv)).2.congr_deriv hlin
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h v (Ioo_subset_Icc_self hv)
  exact abs_half_mul_covariance_groups_le (Nat.cast_nonneg _)
    (Finset.abs_sum_le_mul_sum_of_abs_le _ fun i _ => (h1 i).2 ω)
    (Finset.abs_sum_le_mul_sum_of_abs_le _ fun i _ =>
      Finset.abs_sum_le_mul_sum_of_abs_le _ fun j hj => (h2 i j hj).2 ω)
    (Finset.abs_sum_le_mul_sum_of_abs_le _ fun i _ => (h3 i).2 ω) (h4.2 ω)
    (Finset.abs_sum_le_mul_sum_of_abs_le _ fun j _ => (h5 j).2 ω) (h6.2 ω)

end SqrtPath

end ConfinedExtended

end MeasureTheory
