/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedSteinCoord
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

/-- Differentiating in `v ∈ (0, 1)` under the shared standard Gaussian `w ~ γ_sh` for a confined
extended replica Gibbs state: the derivative of a quenched average of a product of functions of a
moving field, for the confined base law of the replicas. -/
private theorem hasDerivAt_integral_w_pi_tilted_prod_gaussianReal_sqrt [Fintype K] [Fintype R]
    [DecidableEq R] {κ B₀ : ℝ} (hκ : 0 < κ) {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2)
    (X : E → K → ℝ) (Y : K → ℝ) (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (c_ξ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0)
    {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
    {M₀ M₁ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
    {f : (R → E) → ℝ} (hf : Measurable f) {C_f : ℝ} {m_f : ℕ}
    (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f)
    {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) :
    let γ_sh := Measure.pi fun _ : K => gaussianReal 0 1
    let S (v : ℝ) (w : K → ℝ) (p : E × ℝ) : ℝ :=
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c_ξ * p.2)
    let S' (v : ℝ) (w : K → ℝ) (p : E × ℝ) : ℝ :=
      1 / (2 * Real.sqrt v) * (X p.1 ⬝ᵥ w) + -(1 / (2 * Real.sqrt (1 - v))) * (Y ⬝ᵥ w + c_ξ * p.2)
    let ν (v : ℝ) (w : K → ℝ) : Measure (E × ℝ) :=
      (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ p.1 + u (S v w p))
    let ψ_d (r : R) (x : ℝ) : ℝ := deriv (ψ r) x + ψ r x * deriv u x
    HasDerivAt
      (fun v => ∫ w, ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * ∏ r, ψ r (S v w (σ r))
        ∂(Measure.pi fun _ : R => ν v w) ∂γ_sh)
      ((∑ i : R, ∫ w, ∫ σ : R → E × ℝ,
          f (fun r => (σ r).1) * S' v₀ w (σ i) *
            (ψ_d i (S v₀ w (σ i)) * ∏ r ∈ Finset.univ.erase i, ψ r (S v₀ w (σ r)))
          ∂(Measure.pi fun _ : R => ν v₀ w) ∂γ_sh) -
        (Fintype.card R : ℝ) * ∫ w, ∫ σ : Option R → E × ℝ,
          f (fun r => (σ (some r)).1) * S' v₀ w (σ none) *
            (∏ r, ψ r (S v₀ w (σ (some r)))) * deriv u (S v₀ w (σ none))
          ∂(Measure.pi fun _ : Option R => ν v₀ w) ∂γ_sh) v₀ := by
  intro γ_sh S S' ν ψ_d
  obtain ⟨hν₀, hν⟩ := tilted_prod_gaussianReal_add_eq_tilted_tilted μ hκ hE₀m hE₀_conf
  set ν₀ : Measure (E × ℝ) := (μ.prod (gaussianReal 0 1)).tilted fun p => E₀ p.1 with hν₀_def
  -- a neighbourhood of `v₀` on which the coefficients of `S'` are bounded
  obtain ⟨δ, hδ, hδv, hδv'⟩ : ∃ δ > 0, δ < v₀ ∧ δ < 1 - v₀ := by
    obtain ⟨δ, h0, h1⟩ := exists_between (lt_min hv₀.1 (sub_pos.2 hv₀.2))
    exact ⟨δ, h0, lt_min_iff.1 h1⟩
  have hU : Ioo δ (1 - δ) ∈ 𝓝 v₀ := Ioo_mem_nhds hδv (by linarith)
  set β : ℝ := 1 / (2 * Real.sqrt δ)
  set L : ℝ := β * (|L_X| + ∑ k, |Y k| + |c_ξ|)
  have hcoeff {v : ℝ} (hv : δ ≤ v) : |1 / (2 * Real.sqrt v)| ≤ β :=
    Real.abs_one_div_two_mul_sqrt_le hδ hv
  have hS'b v (hv : v ∈ Ioo δ (1 - δ)) (w : K → ℝ) (p : E × ℝ) :
      |S' v w p| ≤ L * (1 + ∑ k, |w k|) * (1 + ‖p‖) ^ (n_X + 1) :=
    abs_mul_dotProduct_add_mul_dotProduct_add_le hXb Y (hcoeff hv.1.le)
      ((abs_neg _).trans_le (hcoeff (by linarith [hv.2]))) c_ξ w p
  obtain ⟨V, hVm, hVi, hV⟩ := exists_forall_exp_le_mul_integral_exp_tilted_prod_gaussianReal
    (K := K) μ hκ hE₀m hE₀_conf hu hu0 hD₁ (|L_X| * 2 ^ n_X + ∑ k, |Y k|) |c_ξ|
  have hfR := abs_comp_le_prod_of_injective hfb (g := Prod.fst (α := E) (β := ℝ)) norm_fst_le
    Function.injective_id
  have hpoly {G : (R → E × ℝ) → ℝ} (hG : Measurable G) {C : ℝ} {m : ℕ}
      (hGb : ∀ σ, |G σ| ≤ C * ∏ o, (1 + ‖σ o‖) ^ m) : Integrable G (Measure.pi fun _ => ν₀) :=
    integrable_pi_tilted_prod_gaussianReal_base_of_poly μ hκ hE₀m hE₀_conf hG hGb
  have hmom : Integrable (fun p : E × ℝ => (1 + ‖p‖) ^ (n_X + 1)) ν₀ :=
    integrable_tilted_prod_gaussianReal_base_of_poly μ hκ hE₀m hE₀_conf (by fun_prop) (C := 1)
      fun p => by rw [one_mul, abs_of_nonneg (by positivity)]
  have hF : Integrable (fun σ : R → E × ℝ => f fun r => (σ r).1) (Measure.pi fun _ => ν₀) :=
    hpoly (by fun_prop) hfR
  have hprod {G : (R → E × ℝ) → ℝ} (hG : Integrable G (Measure.pi fun _ => ν₀)) :=
    ((hVi (Fintype.card R + 1) 1).const_mul L).mul_prod hG
  have h := hasDerivAt_integral_integral_pi_tilted_mul_prod_comp_field (P := γ_sh) (μ := ν₀) hU
    (S := S) (S' := S') (fun v _ => by dsimp only [S]; fun_prop [dotProduct])
    (fun v _ => by dsimp only [S']; fun_prop [dotProduct])
    (fun w p v hv => (hasDerivAt_sqrt_mul_add_sqrt_one_sub_mul (hδ.trans hv.1).ne'
      (by linarith [hv.2] : v < 1).ne _ _).congr_deriv (by dsimp only [S']; ring))
    (fun w => hmom.const_mul _) hS'b hu hu0 hD₁ hVm
    (fun v hv w => by
      have hv1 : v ≤ 1 := by linarith [hv.2]
      dsimp only [S]
      simp only [mul_dotProduct_add_mul_dotProduct_add]
      exact hV (fun k => ((hXm k).const_mul _).add_const _)
        (abs_sqrt_path_coeff_le_of_norm_le_one hXb Y (hδ.trans hv.1).le hv1)
        ((abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _)
          (abs_sqrt_le_one (by linarith [hδ, hv.1])))) w)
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

/-- Bounds for `ψ r`, `u'`, the first two derivatives of `ψ r * exp u` relative to `exp u`, and the
second derivative of `exp u` relative to `exp u`, by powers of one number `B ≥ 1`. -/
theorem abs_tiltedDeriv_le_pow {R : Type*} {ψ : R → ℝ → ℝ} {u : ℝ → ℝ} {M₀ M₁ M₂ D₁ D₂ : ℝ}
    (hM₀ : ∀ r x, |ψ r x| ≤ M₀) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
    (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) :
    let B : ℝ := 1 + |M₀| + |M₁| + |M₂| + |D₁| + |D₂|
    1 ≤ B ∧ (∀ r x, |ψ r x| ≤ B) ∧ (∀ r x, |deriv (ψ r) x| ≤ B) ∧
      (∀ x, |deriv u x| ≤ B) ∧ (∀ x, |deriv (deriv u) x| ≤ B) ∧
      (∀ r x, |deriv (ψ r) x + ψ r x * deriv u x| ≤ B ^ 2) ∧
      (∀ r x, |deriv (deriv (ψ r)) x + 2 * deriv (ψ r) x * deriv u x +
        ψ r x * deriv (deriv u) x + ψ r x * deriv u x ^ 2| ≤ B ^ 3) ∧
      ∀ x, |deriv (deriv u) x + deriv u x ^ 2| ≤ B ^ 2 := by
  intro B
  obtain ⟨t, ht⟩ : ∃ t, t = |M₀| + |M₁| + |M₂| + |D₁| + |D₂| := ⟨_, rfl⟩
  have hB : B = 1 + t := by rw [ht]; ring
  have h (y M : ℝ) (hy : |y| ≤ M) (hM : |M| ≤ t) : |y| ≤ t := hy.trans ((le_abs_self M).trans hM)
  have a0 := abs_nonneg M₀; have a1 := abs_nonneg M₁; have a2 := abs_nonneg M₂
  have a3 := abs_nonneg D₁; have a4 := abs_nonneg D₂
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have b0 r x := h _ _ (hM₀ r x) (by linarith only [ht, a1, a2, a3, a4])
  have b1 r x := h _ _ (hM₁ r x) (by linarith only [ht, a0, a2, a3, a4])
  have b2 r x := h _ _ (hM₂ r x) (by linarith only [ht, a0, a1, a3, a4])
  have b3 x := h _ _ (hD₁ x) (by linarith only [ht, a0, a1, a2, a4])
  have b4 x := h _ _ (hD₂ x) (by linarith only [ht, a0, a1, a2, a3])
  have hsq (x : ℝ) : |deriv u x ^ 2| ≤ t ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (b3 x) 2
  have htB : t ≤ B := hB ▸ le_add_of_nonneg_left zero_le_one
  refine ⟨hB ▸ le_add_of_nonneg_right ht0, fun r x => (b0 r x).trans htB,
    fun r x => (b1 r x).trans htB, fun x => (b3 x).trans htB, fun x => (b4 x).trans htB,
    fun r x => ?_, fun r x => ?_, fun x => ?_⟩
  · refine (abs_add_le _ _).trans ((add_le_add (b1 r x)
      (abs_mul_le_mul_of_abs_le (b0 r x) (b3 x))).trans ?_)
    rw [hB]
    linarith only [ht0]
  · have h2 : |2 * deriv (ψ r) x| ≤ 2 * t := by
      rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (b1 r x) zero_le_two
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (b2 r x) (abs_mul_le_mul_of_abs_le h2 (b3 x))))
      (abs_mul_le_mul_of_abs_le (b0 r x) (b4 x))))
      (abs_mul_le_mul_of_abs_le (b0 r x) (hsq x))).trans ?_)
    rw [hB]
    linarith only [ht0, pow_nonneg ht0 2, pow_nonneg ht0 3]
  · refine (abs_add_le _ _).trans ((add_le_add (b4 x) (hsq x)).trans ?_)
    rw [hB]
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
  obtain ⟨hB, h0, h1, d1, d2, h01, h02, d12⟩ := abs_tiltedDeriv_le_pow hM₀ hM₁ hM₂ hD₁ hD₂
  have hB1 := le_self_pow₀ hB three_ne_zero
  have hB2 := pow_le_pow_right₀ hB (Nat.le_succ 2)
  exact ⟨_, one_le_pow₀ hB, fun r x => (h0 r x).trans hB1, fun r x => (h1 r x).trans hB1,
    fun x => (d1 x).trans hB1, fun x => (d2 x).trans hB1, fun r x => (h01 r x).trans hB2, h02,
    fun x => (d12 x).trans hB2⟩

/-- **Integration by parts for the velocity of the square-root path.** At `v ∈ (0, 1)` the field is
`S = √v (X ⬝ᵥ w) + √(1 - v) (Y ⬝ᵥ w + c_ξ ξ)`, and `S'` is its derivative in `v`.
For `X ⬝ᵥ Y = 0` the covariance of `S'` of one replica and `S` of another one is
`(X x ⬝ᵥ X y - Y ⬝ᵥ Y) / 2`, and for the same replica it is
`(X x ⬝ᵥ X x - Y ⬝ᵥ Y - c_ξ ^ 2) / 2`. -/
theorem integral_sqrt_path_velocity_mul_prod_pi_tilted [Fintype K] [Fintype R]
    [DecidableEq R] {κ B₀ : ℝ} (hκ : 0 < κ) {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2)
    (X : E → K → ℝ) (Y : K → ℝ) (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (horth : ∀ x, X x ⬝ᵥ Y = 0) (c_ξ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu0 : ∀ x, u x ≤ 0) {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
    {M₀ M₁ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
    {f : (R → E) → ℝ} (hf : Measurable f) {C_f : ℝ} {m_f : ℕ}
    (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (i : R) :
    let γ_sh := Measure.pi fun _ : K => gaussianReal 0 1
    let S (w : K → ℝ) (p : E × ℝ) : ℝ :=
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c_ξ * p.2)
    let S' (w : K → ℝ) (p : E × ℝ) : ℝ :=
      1 / (2 * Real.sqrt v) * (X p.1 ⬝ᵥ w) + -(1 / (2 * Real.sqrt (1 - v))) * (Y ⬝ᵥ w + c_ξ * p.2)
    let ν (w : K → ℝ) : Measure (E × ℝ) :=
      (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ p.1 + u (S w p))
    let C_off (x y : E) : ℝ := X x ⬝ᵥ X y - Y ⬝ᵥ Y
    let C_diag (x : E) : ℝ := X x ⬝ᵥ X x - (Y ⬝ᵥ Y + c_ξ ^ 2)
    let ψ_d (r : R) (x : ℝ) : ℝ := deriv (ψ r) x + ψ r x * deriv u x
    ∫ w, ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * S' w (σ i) * ∏ r, ψ r (S w (σ r))
        ∂(Measure.pi fun _ : R => ν w) ∂γ_sh =
      1 / 2 * (∫ w, ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * C_diag (σ i).1 *
          (ψ_d i (S w (σ i)) * ∏ r ∈ Finset.univ.erase i, ψ r (S w (σ r)))
          ∂(Measure.pi fun _ : R => ν w) ∂γ_sh +
        ∑ j ∈ Finset.univ.erase i, ∫ w, ∫ σ : R → E × ℝ,
          f (fun r => (σ r).1) * C_off (σ i).1 (σ j).1 *
            (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))
          ∂(Measure.pi fun _ : R => ν w) ∂γ_sh -
        (Fintype.card R : ℝ) * ∫ w, ∫ σ : Option R → E × ℝ,
          f (fun r => (σ (some r)).1) * C_off (σ (some i)).1 (σ none).1 *
            (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none))
          ∂(Measure.pi fun _ : Option R => ν w) ∂γ_sh) := by
  intro γ_sh S S' ν C_off C_diag ψ_d
  have h := (stein_pi_tilted_prod_gaussianReal μ hκ hE₀m hE₀_conf
    (fun x k => Real.sqrt v * X x k + Real.sqrt (1 - v) * Y k)
    (fun x k => 1 / (2 * Real.sqrt v) * X x k + -(1 / (2 * Real.sqrt (1 - v))) * Y k)
    (fun k => ((hXm k).const_mul _).add_const _) (fun k => ((hXm k).const_mul _).add_const _)
    (abs_mul_add_mul_le_mul_one_add_norm_pow hXb Y le_rfl le_rfl)
    (abs_mul_add_mul_le_mul_one_add_norm_pow hXb Y le_rfl le_rfl) (Real.sqrt (1 - v) * c_ξ)
    (-(1 / (2 * Real.sqrt (1 - v))) * c_ξ) hu hu0 hD₁ ψ hψd hM₀ hM₁ hf hfb i).2.2.2
  have hdiag (x : E) : 1 / 2 * (X x ⬝ᵥ X x - Y ⬝ᵥ Y) +
      -(1 / (2 * Real.sqrt (1 - v))) * c_ξ * (Real.sqrt (1 - v) * c_ξ) = 1 / 2 * C_diag x := by
    have := (Real.sqrt_pos.2 (sub_pos.2 hv.2)).ne'
    dsimp only [C_diag]
    field_simp
    ring
  dsimp only at h
  simp only [← mul_dotProduct_add_mul_dotProduct_add,
    fun x y => dotProduct_sqrt_path_deriv (horth x) (horth y) hv] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  simp only [↓reduceIte, hdiag] at h
  refine h.trans ?_
  have hc {ι : Type _} [Fintype ι] {G H : (K → ℝ) → (ι → E × ℝ) → ℝ}
      (hGH : ∀ w σ, G w σ = 1 / 2 * H w σ) :
      ∫ w, ∫ σ, G w σ ∂(Measure.pi fun _ : ι => ν w) ∂γ_sh =
        1 / 2 * ∫ w, ∫ σ, H w σ ∂(Measure.pi fun _ : ι => ν w) ∂γ_sh := by
    simp_rw [hGH, integral_const_mul]
  rw [mul_sub, mul_add, Finset.mul_sum, mul_left_comm (1 / 2 : ℝ) (Fintype.card R : ℝ)]
  refine congrArg₂ _ (congrArg₂ _ (hc fun w σ => by ring) (Finset.sum_congr rfl fun j hj =>
    hc fun w σ => ?_)) (congrArg _ (hc fun w σ => by ring))
  rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  ring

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

/-- **Derivative in `v ∈ (0, 1)` and Gaussian integration by parts at fixed confined base energy
`E₀`:** differentiating `v ↦ ∫ w, ⟨f(σ.1) ∏_r ψ_r(S_v(w, σ_r))⟩ ∂γ_sh` at `v₀ ∈ (0, 1)` and
applying `stein_pi_tilted_prod_gaussianReal` to both the `R`-replica sum and the `Option R`
normalizer term produces the five-group continuous-spin covariance formula (diagonal `R` sum,
off-diagonal `R` pair sum, two `Option R` fresh-replica sums, and `Option (Option R)` double-fresh
term). -/
theorem hasDerivAt_integral_pi_tilted_prod_gaussianReal_sqrt [Fintype K] [Fintype R]
    [DecidableEq R] {κ B₀ : ℝ} (hκ : 0 < κ) {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2)
    (X : E → K → ℝ) (Y : K → ℝ) (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (horth : ∀ x, X x ⬝ᵥ Y = 0)
    (c_ξ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u))
    (hu0 : ∀ x, u x ≤ 0) {D₁ D₂ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
    (hψ₂d : ∀ r, Differentiable ℝ (deriv (ψ r)))
    {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀)
    (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
    (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂)
    {f : (R → E) → ℝ} (hf : Measurable f) {C_f : ℝ} {m_f : ℕ}
    (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f)
    {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) :
    let γ_sh := Measure.pi fun _ : K => gaussianReal 0 1
    let S (v : ℝ) (w : K → ℝ) (p : E × ℝ) : ℝ :=
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c_ξ * p.2)
    let ν (v : ℝ) (w : K → ℝ) : Measure (E × ℝ) :=
      (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ p.1 + u (S v w p))
    let C_off (x y : E) : ℝ := X x ⬝ᵥ X y - Y ⬝ᵥ Y
    let C_diag (x : E) : ℝ := X x ⬝ᵥ X x - (Y ⬝ᵥ Y + c_ξ ^ 2)
    let ψ_d (r : R) (x : ℝ) : ℝ := deriv (ψ r) x + ψ r x * deriv u x
    let ψ_dd (r : R) (x : ℝ) : ℝ :=
      deriv (deriv (ψ r)) x + 2 * deriv (ψ r) x * deriv u x +
        ψ r x * deriv (deriv u) x + ψ r x * deriv u x ^ 2
    HasDerivAt
      (fun v => ∫ w, ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * ∏ r, ψ r (S v w (σ r))
        ∂(Measure.pi fun _ : R => ν v w) ∂γ_sh)
      ((1 / 2) * (
        (∑ i : R, ∫ w, ∫ σ : R → E × ℝ,
          f (fun r => (σ r).1) * C_diag (σ i).1 *
            (ψ_dd i (S v₀ w (σ i)) * ∏ r ∈ Finset.univ.erase i, ψ r (S v₀ w (σ r)))
          ∂(Measure.pi fun _ : R => ν v₀ w) ∂γ_sh) +
        (∑ i : R, ∑ j ∈ Finset.univ.erase i, ∫ w, ∫ σ : R → E × ℝ,
          f (fun r => (σ r).1) * C_off (σ i).1 (σ j).1 *
            (ψ_d i (S v₀ w (σ i)) * ψ_d j (S v₀ w (σ j)) *
              ∏ r ∈ (Finset.univ.erase i).erase j, ψ r (S v₀ w (σ r)))
          ∂(Measure.pi fun _ : R => ν v₀ w) ∂γ_sh) -
        (Fintype.card R : ℝ) * ∑ i : R, ∫ w, ∫ σ : Option R → E × ℝ,
          f (fun r => (σ (some r)).1) * C_off (σ (some i)).1 (σ none).1 *
            (ψ_d i (S v₀ w (σ (some i))) *
              ∏ r ∈ Finset.univ.erase i, ψ r (S v₀ w (σ (some r)))) *
            deriv u (S v₀ w (σ none))
          ∂(Measure.pi fun _ : Option R => ν v₀ w) ∂γ_sh -
        (Fintype.card R : ℝ) * ∫ w, ∫ σ : Option R → E × ℝ,
          f (fun r => (σ (some r)).1) * C_diag (σ none).1 *
            (∏ r, ψ r (S v₀ w (σ (some r)))) *
            (deriv (deriv u) (S v₀ w (σ none)) + deriv u (S v₀ w (σ none)) ^ 2)
          ∂(Measure.pi fun _ : Option R => ν v₀ w) ∂γ_sh -
        (Fintype.card R : ℝ) * ∑ j : R, ∫ w, ∫ σ : Option R → E × ℝ,
          f (fun r => (σ (some r)).1) * C_off (σ none).1 (σ (some j)).1 *
            (ψ_d j (S v₀ w (σ (some j))) *
              ∏ r ∈ Finset.univ.erase j, ψ r (S v₀ w (σ (some r)))) *
            deriv u (S v₀ w (σ none))
          ∂(Measure.pi fun _ : Option R => ν v₀ w) ∂γ_sh +
        (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) *
          ∫ w, ∫ σ : Option (Option R) → E × ℝ,
            f (fun r => (σ (some (some r))).1) * C_off (σ none).1 (σ (some none)).1 *
              (∏ r, ψ r (S v₀ w (σ (some (some r))))) *
              deriv u (S v₀ w (σ none)) * deriv u (S v₀ w (σ (some none)))
            ∂(Measure.pi fun _ : Option (Option R) => ν v₀ w) ∂γ_sh))
      v₀ := by
  intro γ_sh S ν C_off C_diag ψ_d ψ_dd
  refine (hasDerivAt_integral_w_pi_tilted_prod_gaussianReal_sqrt μ hκ hE₀m hE₀_conf X Y hXm hXb
    c_ξ hu hu0 hD₁ ψ hψd hM₀ hM₁ hf hfb hv₀).congr_deriv ?_
  -- Regularity and bounds of `ψ_d`:
  obtain ⟨B, -, hψB, hψ'B, hu'B, hu''B, hψdB, hψddB, -⟩ :=
    exists_one_le_abs_tiltedDeriv_le hM₀ hM₁ hM₂ hD₁ hD₂
  have hψd_der (r x) : deriv (ψ_d r) x = ψ_dd r x - ψ_d r x * deriv u x := by
    refine ((hψ₂d r x).hasDerivAt.add
      ((hψd r x).hasDerivAt.mul (hu₂ x).hasDerivAt)).deriv.trans ?_
    dsimp only [ψ_d, ψ_dd]
    ring
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hu'B 0)
  -- 1. Stein IBP on each `i : R` term, for the factors `ψ` with `ψ i` replaced by `ψ_d i`:
  have hself (i : R) : Function.update ψ i (ψ_d i) i = ψ_d i := Function.update_self ..
  have hne {i r : R} (hr : r ≠ i) : Function.update ψ i (ψ_d i) r = ψ r :=
    Function.update_of_ne hr ..
  have hprod {i : R} {s : Finset R} (hs : i ∉ s) (x : R → ℝ) :
      ∏ r ∈ s, Function.update ψ i (ψ_d i) r (x r) = ∏ r ∈ s, ψ r (x r) :=
    Finset.prod_congr rfl fun r hr => by rw [hne (ne_of_mem_of_not_mem hr hs)]
  have hprod' (i : R) (x : R → ℝ) : ∏ r, Function.update ψ i (ψ_d i) r (x r) =
      ψ_d i (x i) * ∏ r ∈ Finset.univ.erase i, ψ r (x r) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hself, hprod (Finset.notMem_erase _ _)]
  have h_term1 (i : R) := integral_sqrt_path_velocity_mul_prod_pi_tilted μ hκ hE₀m hE₀_conf X Y hXm
    hXb horth c_ξ hu hu0 hD₁ (Function.update ψ i (ψ_d i))
    ((Function.forall_update_iff ψ fun _ g => Differentiable ℝ g).2
      ⟨(hψ₂d i).add ((hψd i).mul hu₂), fun r _ => hψd r⟩)
    ((Function.forall_update_iff ψ fun _ g => ∀ x, |g x| ≤ B).2 ⟨hψdB i, fun r _ => hψB r⟩)
    (M₁ := B + B * B) ((Function.forall_update_iff ψ fun _ g => ∀ x, |deriv g x| ≤ B + B * B).2
      ⟨fun x => by
        rw [hψd_der]
        exact (abs_sub _ _).trans
          (add_le_add (hψddB i x) (abs_mul_le_mul_of_abs_le (hψdB i x) (hu'B x))),
        fun r _ x => (hψ'B r x).trans (le_add_of_nonneg_right (mul_nonneg hB0 hB0))⟩) hf hfb hv₀ i
  -- 2. Stein IBP on the `Option R` normalizer term at `i₀ = none`:
  have h_term2 := integral_sqrt_path_velocity_mul_prod_pi_tilted (R := Option R) μ hκ hE₀m hE₀_conf
    X Y hXm hXb horth c_ξ hu hu0 hD₁
    (fun o => o.elim (deriv u) ψ) (Option.rec hu₂ hψd) (M₀ := B) (M₁ := B) (Option.rec hu'B hψB)
    (Option.rec hu''B hψ'B) (f := fun a => f fun r => a (some r))
    (hf.comp (measurable_pi_iff.2 fun r => measurable_pi_apply (some r)))
    (abs_comp_some_le_prod fun b => (hfb b).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (Finset.prod_nonneg fun _ _ => by positivity))) hv₀ none
  have hc {ι : Type _} [Fintype ι] {G H : (K → ℝ) → (ι → E × ℝ) → ℝ} (hGH : ∀ w σ, G w σ = H w σ) :
      ∫ w, ∫ σ, G w σ ∂(Measure.pi fun _ : ι => ν v₀ w) ∂γ_sh =
        ∫ w, ∫ σ, H w σ ∂(Measure.pi fun _ : ι => ν v₀ w) ∂γ_sh := by
    simp_rw [hGH]
  dsimp only at h_term1 h_term2
  simp only [univ_option, Finset.insertNone_erase_none, Finset.sum_map,
    Function.Embedding.some_apply, Finset.prod_map, Finset.insertNone_erase_some,
    Finset.prod_insertNone, Option.elim_none, Option.elim_some, Fintype.card_option,
    Nat.cast_add, Nat.cast_one] at h_term2
  refine sum_sub_mul_eq_half_mul (fun i => ?_) ?_
  · refine ((hc fun w σ => ?_).trans (h_term1 i)).trans (congrArg _ (congrArg₂ _ (congrArg₂ _
      (hc fun w σ => ?_) (Finset.sum_congr rfl fun j hj => hc fun w σ => ?_))
        (congrArg _ (hc fun w σ => ?_))))
    · rw [hprod']
    · simp only [hself, hψd_der, hprod (Finset.notMem_erase _ _)]
      ring
    · have hji := Finset.ne_of_mem_erase hj
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hji.symm, Finset.mem_univ i⟩),
        Finset.erase_right_comm, hprod (fun h => (Finset.notMem_erase i _)
          (Finset.mem_of_mem_erase h)), hne hji, hself]
      ring
    · rw [hprod']
  · refine ((hc fun w σ => ?_).trans h_term2).trans (congrArg _ (congrArg₂ _ (congrArg₂ _
      (hc fun w σ => ?_) (Finset.sum_congr rfl fun j _ => hc fun w σ => ?_))
        (congrArg _ (hc fun w σ => ?_))))
    · ring
    · ring
    · ring
    · dsimp only [C_off, S]
      rw [dotProduct_comm (X (σ (some none)).1) (X (σ none).1)]
      ring

/-- **Uniform bound along the square-root path.** There is one integrable function `W` of the
Gaussian vector `w` such that, for every `v ∈ [0, 1]` and every observable `|G w σ| ≤ C_G ∏ᵢ
(1 + ‖σᵢ‖)^m`, the Gibbs average of `G w` is jointly measurable in the old disorder `ω` and in `w`,
and is at most `C_G (1 + B₀ ω + c₀ ω)^{m |ι|} W w`. -/
theorem exists_forall_abs_integral_pi_tilted_prod_gaussianReal_sqrt_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype K] [Fintype ι]
    {κ : ℝ} (hκ : 0 < κ) {B₀ c₀ : Ω → ℝ} (hB₀ : ∀ ω, 0 ≤ B₀ ω)
    {E₀ : Ω → E → ℝ} (hE₀m : Measurable fun p : Ω × E => E₀ p.1 p.2)
    (hE₀_conf : ∀ ω x, E₀ ω x ≤ B₀ ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hE₀_low : ∀ ω x, ‖x‖ ≤ 1 → -c₀ ω ≤ E₀ ω x)
    (X : E → K → ℝ) (Y : K → ℝ) (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (c_ξ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0)
    {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁) (m : ℕ) :
    ∃ W : (K → ℝ) → ℝ, (∀ w, 0 ≤ W w) ∧ Integrable W (Measure.pi fun _ : K => gaussianReal 0 1) ∧
      ∀ {v : ℝ}, 0 ≤ v → v ≤ 1 → ∀ {G : (K → ℝ) → (ι → E × ℝ) → ℝ},
      Measurable (fun p : (K → ℝ) × (ι → E × ℝ) => G p.1 p.2) →
      ∀ {C_G : ℝ}, 0 ≤ C_G → (∀ w σ, |G w σ| ≤ C_G * ∏ o, (1 + ‖σ o‖) ^ m) →
      Measurable (fun p : Ω × (K → ℝ) => ∫ σ : ι → E × ℝ, G p.2 σ ∂(Measure.pi fun _ : ι =>
        (μ.prod (gaussianReal 0 1)).tilted fun q => E₀ p.1 q.1 +
          u (Real.sqrt v * (X q.1 ⬝ᵥ p.2) + Real.sqrt (1 - v) * (Y ⬝ᵥ p.2 + c_ξ * q.2)))) ∧
      ∀ ω w, |∫ σ : ι → E × ℝ, G w σ ∂(Measure.pi fun _ : ι =>
        (μ.prod (gaussianReal 0 1)).tilted fun q => E₀ ω q.1 +
          u (Real.sqrt v * (X q.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c_ξ * q.2)))| ≤
        C_G * (1 + B₀ ω + c₀ ω) ^ (m * Fintype.card ι) * W w := by
  have hum : Measurable u := hu.continuous.measurable
  have hc₀ (ω : Ω) : 0 ≤ c₀ ω := nonneg_of_confining_of_neg_le (hE₀_conf ω) (hE₀_low ω)
  set s_A : ℝ := |L_X| * 2 ^ n_X + ∑ k : K, |Y k|
  have hs_A : 0 ≤ s_A := by positivity
  obtain ⟨A_m, hAm0, hIm⟩ :=
    exists_integrable_and_abs_le_integral_pi_tilted_prod_gaussianReal (K := K) (ι := ι) μ hκ m
  let W₀ (w : K → ℝ) : ℝ := 1 + |u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_ξ|) + 1 / 2
  refine ⟨fun w => A_m ^ Fintype.card ι * W₀ w ^ (m * Fintype.card ι),
    fun w => by dsimp only [W₀]; positivity,
    ((integrable_const_add_mul_sum_abs_pow_pi_gaussianReal (1 + |u 0| + |D₁| * |c_ξ| + 1 / 2)
      (|D₁| * s_A) (m * Fintype.card ι)).congr (ae_of_all _ fun w => by
        dsimp only [W₀]; ring)).const_mul _,
    fun {v} hv0 hv1 {G} hGm {C_G} hCG0 hGb => ⟨?_, fun ω w => ?_⟩⟩
  · simp only [tilted_prod_gaussianReal_zero_one]
    exact measurable_integral_pi_tilted (μ := μ.prod (volume : Measure ℝ))
      (E := fun (p : Ω × (K → ℝ)) (q : E × ℝ) => E₀ p.1 q.1 +
        u (Real.sqrt v * (X q.1 ⬝ᵥ p.2) + Real.sqrt (1 - v) * (Y ⬝ᵥ p.2 + c_ξ * q.2)) - q.2 ^ 2 / 2)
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

/-- Along the square-root path, the `w`- and replica-average of an observable of polynomial growth
is measurable, polynomially bounded and integrable in the old disorder. -/
theorem measurable_and_abs_le_integral_w_pi_tilted_prod_gaussianReal
    {Ω ι : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) [Fintype K] [Fintype ι]
    {κ : ℝ} (hκ : 0 < κ) {B₀ c₀ : Ω → ℝ} (hB₀ : ∀ ω, 0 ≤ B₀ ω)
    (hmom : ∀ deg : ℕ, Integrable (fun ω => (1 + B₀ ω + c₀ ω) ^ deg) P₀)
    {E₀ : Ω → E → ℝ} (hE₀m : Measurable fun p : Ω × E => E₀ p.1 p.2)
    (hE₀_conf : ∀ ω x, E₀ ω x ≤ B₀ ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hE₀_low : ∀ ω x, ‖x‖ ≤ 1 → -c₀ ω ≤ E₀ ω x)
    (X : E → K → ℝ) (Y : K → ℝ) (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (c_ξ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0)
    {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁) (m : ℕ) :
    ∃ C_dom : ℝ, 0 ≤ C_dom ∧
      ∀ {v : ℝ}, 0 ≤ v → v ≤ 1 →
      ∀ {G : (K → ℝ) → (ι → E × ℝ) → ℝ},
      Measurable (fun p : (K → ℝ) × (ι → E × ℝ) => G p.1 p.2) →
      ∀ {C_G : ℝ}, 0 ≤ C_G →
      (∀ w σ, |G w σ| ≤ C_G * ∏ o, (1 + ‖σ o‖) ^ m) →
      let γ_sh := Measure.pi fun _ : K => gaussianReal 0 1
      let S (w : K → ℝ) (p : E × ℝ) : ℝ :=
        Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c_ξ * p.2)
      let ν (ω : Ω) (w : K → ℝ) : Measure (E × ℝ) :=
        (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ ω p.1 + u (S w p))
      let J (ω : Ω) : ℝ := ∫ w, ∫ σ : ι → E × ℝ, G w σ
        ∂(Measure.pi fun _ : ι => ν ω w) ∂γ_sh
      Measurable J ∧
        (∀ ω, |J ω| ≤ C_G * C_dom * (1 + B₀ ω + c₀ ω) ^ (m * Fintype.card ι)) ∧
        Integrable J P₀ := by
  obtain ⟨W, hW0, hWi, hW⟩ := exists_forall_abs_integral_pi_tilted_prod_gaussianReal_sqrt_le
    (ι := ι) μ hκ hB₀ hE₀m hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ m
  refine ⟨∫ w, W w ∂(Measure.pi fun _ : K => gaussianReal 0 1), integral_nonneg hW0,
    fun {v} hv0 hv1 {G} hGm {C_G} hCG0 hGb => ?_⟩
  intro γ_sh S ν J
  obtain ⟨hm, hb⟩ := hW hv0 hv1 hGm hCG0 hGb
  have hJm : Measurable J := (hm.stronglyMeasurable.integral_prod_right' (ν := γ_sh)).measurable
  have hJb (ω : Ω) : |J ω| ≤ C_G * (∫ w, W w ∂γ_sh) * (1 + B₀ ω + c₀ ω) ^ (m * Fintype.card ι) := by
    refine (norm_integral_le_of_norm_le (hWi.const_mul _) (ae_of_all _ fun w =>
      (Real.norm_eq_abs _).trans_le (hb ω w))).trans_eq ?_
    rw [integral_const_mul]
    ring
  exact ⟨hJm, hJb, ((hmom _).const_mul _).mono' hJm.aestronglyMeasurable (ae_of_all _ hJb)⟩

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
private theorem abs_covariance_le_mul_prod [Fintype K] {ι : Type*} [Fintype ι] {X : E → K → ℝ}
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
private theorem abs_variance_le_mul_prod [Fintype K] {ι : Type*} [Fintype ι] {X : E → K → ℝ}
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

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- An observable times a covariance times a bounded factor grows polynomially. -/
private theorem abs_mul_mul_le_mul_prod {ι : Type*} [Fintype ι] {σ : ι → E × ℝ}
    {F C P a b c : ℝ} {m n : ℕ} (hF : |F| ≤ a * ∏ o, (1 + ‖σ o‖) ^ m)
    (hC : |C| ≤ b * ∏ o, (1 + ‖σ o‖) ^ n) (hP : |P| ≤ c) :
    |F * C * P| ≤ a * b * c * ∏ o, (1 + ‖σ o‖) ^ (m + n) :=
  (abs_mul_le_mul_of_abs_le (abs_mul_le_mul_prod_one_add_norm_pow hF hC) hP).trans_eq (by ring)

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

/-- **Disorder-averaged `v ∈ (0, 1)` derivative and Gaussian integration by parts** for a confined
extended replica Gibbs state over an arbitrary old-disorder space `(Ω, P₀)`. Suppose `E₀ ω` is
jointly measurable with confinement `E₀ ω x ≤ B₀ ω * ‖x‖ - κ * ‖x‖²` and unit-ball lower bound
`-c₀ ω ≤ E₀ ω x`, where `1 + B₀ + c₀ ∈ L^k(P₀)` for every `k : ℕ`. Then the quenched average
`v ↦ ∫ ω, ∫ w, ⟨f(σ.1) ∏_r ψ_r(S_v(w, σ_r))⟩ ∂γ_sh ∂P₀` is differentiable at `v₀ ∈ (0, 1)`, all
six covariance groups are `P₀`-integrable, and its derivative is `(1 / 2)` times their `P₀`-average.
This is the model-free engine for Talagrand's Lemma 3.2.8 and Theorem 3.2.14. -/
theorem hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    [Fintype K] [Fintype R] [DecidableEq R]
    {κ : ℝ} (hκ : 0 < κ)
    {B₀ c₀ : Ω → ℝ} (hB₀ : ∀ ω, 0 ≤ B₀ ω)
    (hmom : ∀ deg : ℕ, Integrable (fun ω => (1 + B₀ ω + c₀ ω) ^ deg) P₀)
    {E₀ : Ω → E → ℝ} (hE₀m : Measurable fun p : Ω × E => E₀ p.1 p.2)
    (hE₀_conf : ∀ ω x, E₀ ω x ≤ B₀ ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hE₀_low : ∀ ω x, ‖x‖ ≤ 1 → -c₀ ω ≤ E₀ ω x)
    (X : E → K → ℝ) (Y : K → ℝ) (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (horth : ∀ x, X x ⬝ᵥ Y = 0)
    (c_ξ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u))
    (hu0 : ∀ x, u x ≤ 0) {D₁ D₂ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
    (hψ₂d : ∀ r, Differentiable ℝ (deriv (ψ r)))
    {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀)
    (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
    (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂)
    {f : (R → E) → ℝ} (hf : Measurable f) {C_f : ℝ} {m_f : ℕ}
    (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f)
    {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) :
    let γ_sh := Measure.pi fun _ : K => gaussianReal 0 1
    let S (v : ℝ) (w : K → ℝ) (p : E × ℝ) : ℝ :=
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c_ξ * p.2)
    let ν (v : ℝ) (ω : Ω) (w : K → ℝ) : Measure (E × ℝ) :=
      (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ ω p.1 + u (S v w p))
    let C_off (x y : E) : ℝ := X x ⬝ᵥ X y - Y ⬝ᵥ Y
    let C_diag (x : E) : ℝ := X x ⬝ᵥ X x - (Y ⬝ᵥ Y + c_ξ ^ 2)
    let ψ_d (r : R) (x : ℝ) : ℝ := deriv (ψ r) x + ψ r x * deriv u x
    let ψ_dd (r : R) (x : ℝ) : ℝ :=
      deriv (deriv (ψ r)) x + 2 * deriv (ψ r) x * deriv u x +
        ψ r x * deriv (deriv u) x + ψ r x * deriv u x ^ 2
    let I_diag1 (i : R) (ω : Ω) : ℝ :=
      ∫ w, ∫ σ : R → E × ℝ,
        f (fun r => (σ r).1) * C_diag (σ i).1 *
          (ψ_dd i (S v₀ w (σ i)) * ∏ r ∈ Finset.univ.erase i, ψ r (S v₀ w (σ r)))
        ∂(Measure.pi fun _ : R => ν v₀ ω w) ∂γ_sh
    let I_off1 (i j : R) (ω : Ω) : ℝ :=
      ∫ w, ∫ σ : R → E × ℝ,
        f (fun r => (σ r).1) * C_off (σ i).1 (σ j).1 *
          (ψ_d i (S v₀ w (σ i)) * ψ_d j (S v₀ w (σ j)) *
            ∏ r ∈ (Finset.univ.erase i).erase j, ψ r (S v₀ w (σ r)))
        ∂(Measure.pi fun _ : R => ν v₀ ω w) ∂γ_sh
    let I_off2 (i : R) (ω : Ω) : ℝ :=
      ∫ w, ∫ σ : Option R → E × ℝ,
        f (fun r => (σ (some r)).1) * C_off (σ (some i)).1 (σ none).1 *
          (ψ_d i (S v₀ w (σ (some i))) *
            ∏ r ∈ Finset.univ.erase i, ψ r (S v₀ w (σ (some r)))) *
          deriv u (S v₀ w (σ none))
        ∂(Measure.pi fun _ : Option R => ν v₀ ω w) ∂γ_sh
    let I_diag2 (ω : Ω) : ℝ :=
      ∫ w, ∫ σ : Option R → E × ℝ,
        f (fun r => (σ (some r)).1) * C_diag (σ none).1 *
          (∏ r, ψ r (S v₀ w (σ (some r)))) *
          (deriv (deriv u) (S v₀ w (σ none)) + deriv u (S v₀ w (σ none)) ^ 2)
        ∂(Measure.pi fun _ : Option R => ν v₀ ω w) ∂γ_sh
    let I_off3 (j : R) (ω : Ω) : ℝ :=
      ∫ w, ∫ σ : Option R → E × ℝ,
        f (fun r => (σ (some r)).1) * C_off (σ none).1 (σ (some j)).1 *
          (ψ_d j (S v₀ w (σ (some j))) *
            ∏ r ∈ Finset.univ.erase j, ψ r (S v₀ w (σ (some r)))) *
          deriv u (S v₀ w (σ none))
        ∂(Measure.pi fun _ : Option R => ν v₀ ω w) ∂γ_sh
    let I_off4 (ω : Ω) : ℝ :=
      ∫ w, ∫ σ : Option (Option R) → E × ℝ,
        f (fun r => (σ (some (some r))).1) * C_off (σ none).1 (σ (some none)).1 *
          (∏ r, ψ r (S v₀ w (σ (some (some r))))) *
          deriv u (S v₀ w (σ none)) * deriv u (S v₀ w (σ (some none)))
        ∂(Measure.pi fun _ : Option (Option R) => ν v₀ ω w) ∂γ_sh
    (∀ i : R, Integrable (I_diag1 i) P₀) ∧
      (∀ i : R, ∀ j ∈ Finset.univ.erase i, Integrable (I_off1 i j) P₀) ∧
      (∀ i : R, Integrable (I_off2 i) P₀) ∧
      Integrable I_diag2 P₀ ∧
      (∀ j : R, Integrable (I_off3 j) P₀) ∧
      Integrable I_off4 P₀ ∧
      HasDerivAt
        (fun v => ∫ ω, ∫ w, ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * ∏ r, ψ r (S v w (σ r))
          ∂(Measure.pi fun _ : R => ν v ω w) ∂γ_sh ∂P₀)
        ((1 / 2) * (
          (∑ i : R, ∫ ω, I_diag1 i ω ∂P₀) +
          (∑ i : R, ∑ j ∈ Finset.univ.erase i, ∫ ω, I_off1 i j ω ∂P₀) -
          (Fintype.card R : ℝ) * ∑ i : R, ∫ ω, I_off2 i ω ∂P₀ -
          (Fintype.card R : ℝ) * ∫ ω, I_diag2 ω ∂P₀ -
          (Fintype.card R : ℝ) * ∑ j : R, ∫ ω, I_off3 j ω ∂P₀ +
          (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) * ∫ ω, I_off4 ω ∂P₀))
        v₀ := by
  intro γ_sh S ν C_off C_diag ψ_d ψ_dd I_diag1 I_off1 I_off2 I_diag2 I_off3 I_off4
  have hc₀ : ∀ ω, 0 ≤ c₀ ω := fun ω =>
    nonneg_of_confining_of_neg_le (hE₀_conf ω) (hE₀_low ω)
  have : IsFiniteMeasure P₀ :=
    (integrable_const_iff.1 (by simpa using hmom 0 : Integrable (fun _ => (1 : ℝ)) P₀)).resolve_left
      one_ne_zero
  obtain ⟨B, hB1, hψB, -, hu'B, -, hψdB, hψddB, hu2B⟩ :=
    exists_one_le_abs_tiltedDeriv_le hM₀ hM₁ hM₂ hD₁ hD₂
  set C_cov : ℝ := (∑ _k : K, |L_X| ^ 2) + (∑ k : K, Y k ^ 2) + c_ξ ^ 2
  have hC_cov : 0 ≤ C_cov := by positivity
  set M : ℝ := |C_f| * C_cov * B ^ (Fintype.card R + 2)
  have hM : 0 ≤ M := by positivity
  -- Bounds: an observable, a covariance, and at most `card R + 2` factors bounded by `B`
  have hf1 : ∀ σ : R → E × ℝ, |f fun r => (σ r).1| ≤ |C_f| * ∏ r, (1 + ‖σ r‖) ^ m_f :=
    abs_comp_le_prod_of_injective hfb norm_fst_le Function.injective_id
  have hP (s : Finset R) (x : R → ℝ) {a b : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
      |a * b * ∏ r ∈ s, ψ r (x r)| ≤ B ^ (Fintype.card R + 2) :=
    (abs_mul_le_mul_of_abs_le (abs_mul_le_mul_of_abs_le ha hb)
      ((s.abs_prod_le_pow_card fun r _ => hψB r (x r)).trans
        (pow_le_pow_right₀ hB1 s.card_le_univ))).trans_eq (by ring)
  have h1B : |(1 : ℝ)| ≤ B := by rwa [abs_one]
  -- Measurability of the factors
  have hum' : Measurable (deriv u) := measurable_deriv u
  have hum'' : Measurable (deriv (deriv u)) := measurable_deriv _
  have hψm (r) : Measurable (ψ r) := (hψd r).continuous.measurable
  have hψm' (r) : Measurable (deriv (ψ r)) := measurable_deriv _
  have hψm'' (r) : Measurable (deriv (deriv (ψ r))) := measurable_deriv _
  obtain ⟨C_R, hC_R, hctrlR⟩ :=
    measurable_and_abs_le_integral_w_pi_tilted_prod_gaussianReal (ι := R) μ P₀ hκ hB₀ hmom
      hE₀m hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ (m_f + 2 * n_X)
  obtain ⟨C_O, hC_O, hctrlO⟩ :=
    measurable_and_abs_le_integral_w_pi_tilted_prod_gaussianReal (ι := Option R) μ P₀ hκ hB₀
      hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ (m_f + 2 * n_X)
  obtain ⟨C_OO, hC_OO, hctrlOO⟩ :=
    measurable_and_abs_le_integral_w_pi_tilted_prod_gaussianReal (ι := Option (Option R)) μ P₀ hκ
      hB₀ hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ (m_f + 2 * n_X)
  have hf2 (σ : Option R → E × ℝ) := abs_comp_some_le_prod hf1 σ
  have hf3 (σ : Option (Option R) → E × ℝ) := abs_comp_some_le_prod hf2 σ
  have g1 (i : R) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) := hctrlR hv.1 hv.2
    (G := fun w σ => f (fun r => (σ r).1) * C_diag (σ i).1 *
      (ψ_dd i (S v w (σ i)) * ∏ r ∈ Finset.univ.erase i, ψ r (S v w (σ r))))
    (by fun_prop [dotProduct]) hM fun w σ => (congrArg abs (by ring)).trans_le
      (abs_mul_mul_le_mul_prod (hf1 σ) (abs_variance_le_mul_prod hXb c_ξ σ i)
        (hP _ (fun r => S v w (σ r)) (hψddB i _) h1B))
  have g2 (i j : R) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) := hctrlR hv.1 hv.2
    (G := fun w σ => f (fun r => (σ r).1) * C_off (σ i).1 (σ j).1 *
      (ψ_d i (S v w (σ i)) * ψ_d j (S v w (σ j)) *
        ∏ r ∈ (Finset.univ.erase i).erase j, ψ r (S v w (σ r))))
    (by fun_prop [dotProduct]) hM fun w σ =>
      abs_mul_mul_le_mul_prod (hf1 σ) (abs_covariance_le_mul_prod hXb c_ξ σ i j)
        (hP _ (fun r => S v w (σ r)) (hψdB i _) (hψdB j _))
  have g3 (i : R) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) := hctrlO hv.1 hv.2
    (G := fun w σ => f (fun r => (σ (some r)).1) * C_off (σ (some i)).1 (σ none).1 *
      (ψ_d i (S v w (σ (some i))) * ∏ r ∈ Finset.univ.erase i, ψ r (S v w (σ (some r)))) *
      deriv u (S v w (σ none)))
    (by fun_prop [dotProduct]) hM fun w σ => (congrArg abs (by beta_reduce; ring)).trans_le
      (abs_mul_mul_le_mul_prod (hf2 σ) (abs_covariance_le_mul_prod hXb c_ξ σ (some i) none)
        (hP _ (fun r => S v w (σ (some r))) (hψdB i (S v w (σ (some i))))
          (hu'B (S v w (σ none)))))
  have g4 {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) := hctrlO hv.1 hv.2
    (G := fun w σ => f (fun r => (σ (some r)).1) * C_diag (σ none).1 *
      (∏ r, ψ r (S v w (σ (some r)))) *
      (deriv (deriv u) (S v w (σ none)) + deriv u (S v w (σ none)) ^ 2))
    (by fun_prop [dotProduct]) hM fun w σ => (congrArg abs (by beta_reduce; ring)).trans_le
      (abs_mul_mul_le_mul_prod (hf2 σ) (abs_variance_le_mul_prod hXb c_ξ σ none)
        (hP _ (fun r => S v w (σ (some r))) (hu2B _) h1B))
  have g5 (j : R) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) := hctrlO hv.1 hv.2
    (G := fun w σ => f (fun r => (σ (some r)).1) * C_off (σ none).1 (σ (some j)).1 *
      (ψ_d j (S v w (σ (some j))) * ∏ r ∈ Finset.univ.erase j, ψ r (S v w (σ (some r)))) *
      deriv u (S v w (σ none)))
    (by fun_prop [dotProduct]) hM fun w σ => (congrArg abs (by beta_reduce; ring)).trans_le
      (abs_mul_mul_le_mul_prod (hf2 σ) (abs_covariance_le_mul_prod hXb c_ξ σ none (some j))
        (hP _ (fun r => S v w (σ (some r))) (hψdB j (S v w (σ (some j))))
          (hu'B (S v w (σ none)))))
  have g6 {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) := hctrlOO hv.1 hv.2
    (G := fun w σ => f (fun r => (σ (some (some r))).1) * C_off (σ none).1 (σ (some none)).1 *
      (∏ r, ψ r (S v w (σ (some (some r))))) *
      deriv u (S v w (σ none)) * deriv u (S v w (σ (some none))))
    (by fun_prop [dotProduct]) hM fun w σ => (congrArg abs (by beta_reduce; ring)).trans_le
      (abs_mul_mul_le_mul_prod (hf3 σ) (abs_covariance_le_mul_prod hXb c_ξ σ none (some none))
        (hP _ (fun r => S v w (σ (some (some r)))) (hu'B (S v w (σ none)))
          (hu'B (S v w (σ (some none))))))
  have hv₀' := Ioo_subset_Icc_self hv₀
  refine ⟨fun i => (g1 i hv₀').2.2, fun i j _ => (g2 i j hv₀').2.2, fun i => (g3 i hv₀').2.2,
    (g4 hv₀').2.2, fun j => (g5 j hv₀').2.2, (g6 hv₀').2.2, ?_⟩
  -- A common integrable majorant of the derivative
  have hbig {J : ℝ → Ω → ℝ} {C : ℝ} {n : ℕ} (hC : 0 ≤ C) (hn : n ≤ Fintype.card R + 2)
      (h : ∀ v ∈ Icc (0 : ℝ) 1, ∀ ω, |J v ω| ≤ C * (1 + B₀ ω + c₀ ω) ^ ((m_f + 2 * n_X) * n)) :
      (fun p : ℝ × Ω => J p.1 p.2) =O[𝓟 (Ioo 0 1 ×ˢ univ)] fun p : ℝ × Ω =>
        (1 + B₀ p.2 + c₀ p.2) ^ ((m_f + 2 * n_X) * (Fintype.card R + 2)) := by
    refine Asymptotics.isBigO_principal.2 ⟨C, fun p hp =>
      (h p.1 (Ioo_subset_Icc_self hp.1) p.2).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    exact (pow_le_pow_right₀ (by linarith [hB₀ p.2, hc₀ p.2]) (Nat.mul_le_mul_left _ hn)).trans
      (le_abs_self _)
  have hR : Fintype.card R ≤ Fintype.card R + 2 := Nat.le_add_right _ _
  have hO : Fintype.card (Option R) ≤ Fintype.card R + 2 := by simp
  have hOO : Fintype.card (Option (Option R)) ≤ Fintype.card R + 2 := by simp
  have b1 (i) := hbig (mul_nonneg hM hC_R) hR fun v hv => (g1 i hv).2.1
  have b2 (i j) := hbig (mul_nonneg hM hC_R) hR fun v hv => (g2 i j hv).2.1
  have b3 (i) := hbig (mul_nonneg hM hC_O) hO fun v hv => (g3 i hv).2.1
  have b4 := hbig (mul_nonneg hM hC_O) hO fun v hv => (g4 hv).2.1
  have b5 (j) := hbig (mul_nonneg hM hC_O) hO fun v hv => (g5 j hv).2.1
  have b6 := hbig (mul_nonneg hM hC_OO) hOO fun v hv => (g6 hv).2.1
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_principal.1
    (((((((Asymptotics.IsBigO.fun_sum fun i (_ : i ∈ Finset.univ) => b1 i).add
      (Asymptotics.IsBigO.fun_sum fun i (_ : i ∈ Finset.univ) =>
        Asymptotics.IsBigO.fun_sum fun j (_ : j ∈ Finset.univ.erase i) => b2 i j)).sub
      ((Asymptotics.IsBigO.fun_sum fun i (_ : i ∈ Finset.univ) => b3 i).const_mul_left
        (Fintype.card R : ℝ))).sub (b4.const_mul_left (Fintype.card R : ℝ))).sub
      ((Asymptotics.IsBigO.fun_sum fun j (_ : j ∈ Finset.univ) => b5 j).const_mul_left
        (Fintype.card R : ℝ))).add
      (b6.const_mul_left ((Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1)))).const_mul_left
      (1 / 2 : ℝ))
  obtain ⟨_, -, hctrlF⟩ :=
    measurable_and_abs_le_integral_w_pi_tilted_prod_gaussianReal (ι := R) μ P₀ hκ hB₀ hmom
      hE₀m hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ m_f
  have hFi {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) := (hctrlF hv.1 hv.2
    (G := fun w σ => f (fun r => (σ r).1) * ∏ r, ψ r (S v w (σ r)))
    (by fun_prop [dotProduct]) (C_G := |C_f| * B ^ Fintype.card R) (by positivity) fun w σ =>
      (abs_mul_le_mul_of_abs_le (hf1 σ) <|
        Finset.univ.abs_prod_le_pow_card fun r _ => hψB r _).trans_eq
          (by rw [Finset.card_univ]; ring)).2.2
  obtain ⟨hDi, hlin⟩ := integrable_and_integral_half_mul_covariance_groups
    (fun i => (g1 i hv₀').2.2) (fun i j _ => (g2 i j hv₀').2.2) (fun i => (g3 i hv₀').2.2)
    (g4 hv₀').2.2 (fun j => (g5 j hv₀').2.2) (g6 hv₀').2.2 (Fintype.card R : ℝ)
  have hnhds := Ioo_mem_nhds hv₀.1 hv₀.2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds
    (eventually_of_mem hnhds fun v hv => (hFi (Ioo_subset_Icc_self hv)).aestronglyMeasurable)
    (hFi hv₀') hDi.aestronglyMeasurable
    (ae_of_all _ fun ω v hv => hc (v, ω) ⟨hv, mem_univ _⟩) ((hmom _).norm.const_mul c)
    (ae_of_all _ fun ω v hv => hasDerivAt_integral_pi_tilted_prod_gaussianReal_sqrt μ hκ
      (hE₀m.comp measurable_prodMk_left) (hE₀_conf ω) X Y hXm hXb horth c_ξ hu hu₂
      hu0 hD₁ hD₂ ψ hψd hψ₂d hM₀ hM₁ hM₂ hf hfb hv)).2.congr_deriv hlin

end ConfinedExtended

end MeasureTheory
