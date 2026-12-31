/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.FreeEnergyGronwall
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.IidSumExpansion
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.MomentODEInduction
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Data.Nat.Recurrence
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.FreeEnergyPathODE

/-!
# Central limit theorem for the free energy of the perceptron (Talagrand Theorem 2.5.3)

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.5, Theorem 2.5.3.

For `N + 1` spins and `M` constraints with load `α = M / (N + 1)`, let `(q, r)` solve the
replica-symmetric fixed-point system (2.68) under (2.7) and `α K ≤ 1`. Along the interpolating path
`s ∈ [0, 1]`, the centered random free energy `V(s) = A(s) - RS(s)` has moments
`ψ_k(s) = 𝔼[V(s)^k]` satisfying `hasDerivAt_interpolating_centered_moment_pow` (Eq. (2.108)).
The a priori Grönwall bound and the remainder estimates (2.109) reduce Eq. (2.108) to
$$\psi_k'(s) = -\frac{r q}{2 (N + 1)}\,k (k - 1)\,\psi_{k - 2}(s) +
  O\bigl((N + 1)^{-(k + 1)/2}\bigr).$$

At the decoupled endpoint `s = 0`, `V(0)` is the sum of two independent centered i.i.d. averages:
1. the `N + 1` spin terms `log cosh(z'_i √r) - 𝔼 log cosh(z √r)` with variance
   `v_X = 𝔼(log cosh(z √r))² - (𝔼 log cosh(z √r))²`, and
2. the `M` constraint terms `log 𝔼_ξ exp u(θ_j) - 𝔼 log 𝔼_ξ exp u(θ)` (`θ = √q z + √(1 - q) ξ`)
   with variance `v_Y = 𝔼(log 𝔼_ξ exp u(θ))² - (𝔼 log 𝔼_ξ exp u(θ))²`, contributing `α v_Y` to the
   scaled variance of `V(0)`.

Thus `b(s) = v_X + α v_Y - r q s` satisfies `b'(s) = -r q` and matches the decoupled variance
`v_X + α v_Y` at `s = 0`. Two-step induction on `k` gives the bound uniform in `s ∈ [0, 1]`.
Evaluating at `s = 1` gives the perceptron fluctuation variance
$$b = \mathbb{E}\bigl(\log \cosh(z\sqrt{r})\bigr)^2 -
  \bigl(\mathbb{E}\log \cosh(z\sqrt{r})\bigr)^2 +
  \alpha\Bigl(\mathbb{E}\bigl(\log\mathbb{E}_\xi \exp u(\theta)\bigr)^2 -
    \bigl(\mathbb{E}\log\mathbb{E}_\xi \exp u(\theta)\bigr)^2\Bigr) - q r.$$
Note on Talagrand's printed formula: Talagrand's display in Theorem 2.5.3 omits the constraint
variance term `α Var_z(log 𝔼_ξ exp u(θ))` from `b` (and prints `p_{N, M}(u)` for the random free
energy `(N + 1)⁻¹ log Z_{N+1, M}(u)`). The independent constraint sum contributes its variance at
`s = 0`. The printed reference is recovered when the weighted correction
vanishes, including at `q = 0`, or when the Gaussian moment is zero in odd order.

## Main declarations

* `SpinGlasses.interpolating_free_energy_clt`: moment CLT on `s ∈ [0, 1]`.
* `SpinGlasses.perceptron_free_energy_clt`: Theorem 2.5.3 with the corrected variance.
* `SpinGlasses.perceptron_free_energy_clt_of_constraint_var_contribution_eq_zero_or_odd`: the
  printed `b = 𝔼(log cosh(z √r))² - (𝔼 log cosh(z √r))² - q r` when the contribution of the
  constraint variance is zero, or when `k` is odd.

The constant `K` depends only on `D`, so one load condition works for all orders `k`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

open scoped InterpolatingNotation

/-- The standard Gaussian law on `ℝ`. -/
local notation "γ" => gaussianReal 0 1

/-! ### Section 1: Abstract linear-path CLT induction on `[0, 1]` -/

/-- **One step of the linear-path CLT induction on `[0, 1]`:**
if `ψ` is continuous on `[0, 1]`, satisfies
`ψ'(t) = ((m (m - 1) / 2) ε² B) ψp(t) + D` on `(0, 1)` with `|D| ≤ C_rem ε^{m+1}`, `ψp` is within
`C_ind ε^{m-1}` of the degree-`(m - 2)` reference on `[0, 1]`, and `ψ(0)` is within `C_dec ε^{m+1}`
of the degree-`m` reference at `0`, then for all `s ∈ [0, 1]`,
`|ψ(s) - ε^m a(m) (b₀ + B s)^{m/2}| ≤ (C_dec + C_rem + (m (m - 1) / 2) B_max C_ind) ε^{m+1}`
whenever `|B| ≤ B_max`. -/
private lemma abs_sub_linear_clt_ref_le
    {ε b₀ B B_max : ℝ} (hε : 0 < ε) (hB : |B| ≤ B_max)
    {a : ℕ → ℝ} (ha1 : a 1 = 0) (ha : ∀ n, a (n + 2) = (n + 1) * a n)
    {m : ℕ} (hm : 1 ≤ m)
    {ψ ψp : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Icc 0 1))
    {C_rem C_ind C_dec : ℝ} (hCrem0 : 0 ≤ C_rem) (hCind0 : 0 ≤ C_ind)
    (hode : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ D,
      HasDerivAt ψ (((m : ℝ) * ((m : ℝ) - 1) / 2 * ε ^ 2 * B) * ψp t + D) t ∧
      |D| ≤ C_rem * ε ^ (m + 1))
    (hind : ∀ t ∈ Icc (0 : ℝ) 1,
      |ψp t - ε ^ (m - 2) * a (m - 2) * (b₀ + B * t) ^ ((m - 2) / 2)| ≤ C_ind * ε ^ (m - 1))
    (hdec : |ψ 0 - ε ^ m * a m * b₀ ^ (m / 2)| ≤ C_dec * ε ^ (m + 1))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |ψ s - ε ^ m * a m * (b₀ + B * s) ^ (m / 2)| ≤
      (C_dec + C_rem + (m : ℝ) * ((m : ℝ) - 1) / 2 * B_max * C_ind) * ε ^ (m + 1) := by
  have hBmax0 : 0 ≤ B_max := (abs_nonneg B).trans hB
  let c : ℝ := (m : ℝ) * ((m : ℝ) - 1) / 2
  have hc0 : 0 ≤ c := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    dsimp only [c]; nlinarith
  let ref (t : ℝ) : ℝ := ε ^ m * a m * (b₀ + B * t) ^ (m / 2)
  let Δ (t : ℝ) : ℝ := ψ t - ref t
  have hΔ_cont : ContinuousOn Δ (Icc 0 1) :=
    hψ_cont.sub (by dsimp only [ref]; fun_prop)
  let K_lip : ℝ := (C_rem + c * B_max * C_ind) * ε ^ (m + 1)
  have hε_split : ε ^ 2 * ε ^ (m - 1) = ε ^ (m + 1) := by
    rw [← pow_add]; congr 1; omega
  have hΔ_der : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d, HasDerivAt Δ d t ∧ |d| ≤ K_lip := by
    intro t ht
    obtain ⟨D, hD, hDb⟩ := hode t ht
    let d_ref := (c * ε ^ 2 * B) * (ε ^ (m - 2) * a (m - 2) * (b₀ + B * t) ^ ((m - 2) / 2))
    have hb_lin : HasDerivAt (fun s' => b₀ + B * s') B t := by
      simpa using ((hasDerivAt_id t).const_mul B).const_add b₀
    have href_d : HasDerivAt ref d_ref t :=
      (Real.hasDerivAt_clt_ref (ε := ε) ha1 ha hb_lin hm).congr_deriv
        (by dsimp only [d_ref, c]; ring)
    refine ⟨(c * ε ^ 2 * B) * ψp t + D - d_ref, hD.sub href_d, ?_⟩
    have hrew : (c * ε ^ 2 * B) * ψp t + D - d_ref =
        D + (c * ε ^ 2 * B) *
          (ψp t - ε ^ (m - 2) * a (m - 2) * (b₀ + B * t) ^ ((m - 2) / 2)) := by
      dsimp only [d_ref]; ring
    rw [hrew]
    calc |D + (c * ε ^ 2 * B) *
            (ψp t - ε ^ (m - 2) * a (m - 2) * (b₀ + B * t) ^ ((m - 2) / 2))|
        ≤ |D| + |c * ε ^ 2 * B| *
            |ψp t - ε ^ (m - 2) * a (m - 2) * (b₀ + B * t) ^ ((m - 2) / 2)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ C_rem * ε ^ (m + 1) + (c * ε ^ 2 * B_max) * (C_ind * ε ^ (m - 1)) := by
          refine add_le_add hDb ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg hc0 (sq_nonneg ε))]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hB (mul_nonneg hc0 (sq_nonneg ε)))
            (hind t ⟨ht.1.le, ht.2.le⟩) (abs_nonneg _) (by positivity)
      _ = K_lip := by dsimp only [K_lip]; rw [← hε_split]; ring
  have hinc := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hΔ_cont hΔ_der
    (left_mem_Icc.2 zero_le_one) hs
  have hs_le1 : |s - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hs.1]; exact hs.2
  have hK0 : 0 ≤ K_lip := by dsimp only [K_lip]; positivity
  have hΔ0 : |Δ 0| ≤ C_dec * ε ^ (m + 1) := by
    dsimp only [Δ, ref]; simpa only [mul_zero, add_zero] using hdec
  calc |Δ s| = |Δ 0 + (Δ s - Δ 0)| := by ring_nf
    _ ≤ |Δ 0| + |Δ s - Δ 0| := abs_add_le _ _
    _ ≤ C_dec * ε ^ (m + 1) + K_lip * 1 :=
        add_le_add hΔ0 (hinc.trans (mul_le_mul_of_nonneg_left hs_le1 hK0))
    _ = (C_dec + C_rem + c * B_max * C_ind) * ε ^ (m + 1) := by dsimp only [K_lip]; ring

/-- **Two-step recursion constants for the `[0, 1]` CLT:** given `B_max ≥ 0` and nonnegative
sequences `C_rem, C_dec`, builds `C : ℕ → ℝ` with `C m ≥ 0`, `C 0 = 0`, and
`C_dec m + C_rem m + (m (m - 1) / 2) B_max C (m - 2) ≤ C m` for all `m ≥ 1`. -/
private lemma exists_linear_clt_const (B_max : ℝ) (hBmax0 : 0 ≤ B_max)
    (C_rem C_dec : ℕ → ℝ) (hrem0 : ∀ m, 0 ≤ C_rem m) (hdec0 : ∀ m, 0 ≤ C_dec m) :
    ∃ C : ℕ → ℝ, C 0 = 0 ∧ (∀ m, 0 ≤ C m) ∧ ∀ m, 1 ≤ m →
      C_dec m + C_rem m + (m : ℝ) * ((m : ℝ) - 1) / 2 * B_max * C (m - 2) ≤ C m := by
  let u (m : ℕ) : ℝ := C_dec m + C_rem m
  let w (m : ℕ) : ℝ := (m : ℝ) * ((m : ℝ) - 1) / 2 * B_max
  let C : ℕ → ℝ := Nat.twoStepInduction 0 (u 1) (fun k a _ => u (k + 2) + w (k + 2) * a)
  have hC (k : ℕ) : C (k + 2) = u (k + 2) + w (k + 2) * C k := rfl
  have hu0 (m : ℕ) : 0 ≤ u m := add_nonneg (hdec0 m) (hrem0 m)
  have hw0 (m : ℕ) (hm : 1 ≤ m) : 0 ≤ w m := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    dsimp only [w]; positivity
  have hC_nonneg : ∀ m, 0 ≤ C m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases m with _ | _ | k
      · simp [C, Nat.twoStepInduction]
      · exact hu0 1
      · rw [hC]
        exact add_nonneg (hu0 _) (mul_nonneg (hw0 (k + 2) (by omega)) (ih k (by omega)))
  refine ⟨C, rfl, hC_nonneg, fun m hm => ?_⟩
  rcases m with _ | _ | k
  · omega
  · simp [C, u, w, Nat.twoStepInduction]
  · exact le_of_eq rfl

/-- **Two-step induction for the linear-path CLT:** if every `ψ_m` (`ψ_0 = 1`) is continuous on
`[0, 1]`, solves the ODE of `abs_sub_linear_clt_ref_le` with `ψ_{m-2}` on the right-hand side, and
is close to the reference at `0`, then every `ψ_m` is close to the reference on `[0, 1]`. -/
private lemma abs_sub_linear_clt_ref_le_of_ode
    {ε b₀ B B_max : ℝ} (hε : 0 < ε) (hB : |B| ≤ B_max)
    {a : ℕ → ℝ} (ha0 : a 0 = 1) (ha1 : a 1 = 0) (ha : ∀ n, a (n + 2) = (n + 1) * a n)
    {C_rem C_dec C : ℕ → ℝ} (hrem : ∀ m, 0 ≤ C_rem m) (hC : ∀ m, 0 ≤ C m)
    (hrec : ∀ m, 1 ≤ m →
      C_dec m + C_rem m + (m : ℝ) * ((m : ℝ) - 1) / 2 * B_max * C (m - 2) ≤ C m)
    {ψ : ℕ → ℝ → ℝ} (hψ0 : ∀ t, ψ 0 t = 1) (hψ : ∀ m, ContinuousOn (ψ m) (Icc 0 1))
    (hode : ∀ m, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ D,
      HasDerivAt (ψ m) (((m : ℝ) * ((m : ℝ) - 1) / 2 * ε ^ 2 * B) * ψ (m - 2) t + D) t ∧
      |D| ≤ C_rem m * ε ^ (m + 1))
    (hdec : ∀ m, |ψ m 0 - ε ^ m * a m * b₀ ^ (m / 2)| ≤ C_dec m * ε ^ (m + 1))
    (m : ℕ) : ∀ t ∈ Icc (0 : ℝ) 1,
      |ψ m t - ε ^ m * a m * (b₀ + B * t) ^ (m / 2)| ≤ C m * ε ^ (m + 1) := by
  have hzero (t : ℝ) : |ψ 0 t - ε ^ 0 * a 0 * (b₀ + B * t) ^ (0 / 2)| = 0 := by
    simp [hψ0, ha0]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t ht
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [hzero]
      exact mul_nonneg (hC 0) (by positivity)
    have hprev : ∀ t' ∈ Icc (0 : ℝ) 1,
        |ψ (m - 2) t' - ε ^ (m - 2) * a (m - 2) * (b₀ + B * t') ^ ((m - 2) / 2)| ≤
          C (m - 2) * ε ^ (m - 1) := by
      intro t' ht'
      rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · obtain rfl : m = 1 := by omega
        rw [show 1 - 2 = 0 by rfl, hzero]
        exact mul_nonneg (hC 0) (by positivity)
      · have h := ih (m - 2) (by omega) t' ht'
        rwa [show m - 2 + 1 = m - 1 by omega] at h
    exact (abs_sub_linear_clt_ref_le hε hB ha1 ha hm (hψ m) (hrem m) (hC (m - 2)) (hode m) hprev
      (hdec m) ht).trans (mul_le_mul_of_nonneg_right (hrec m hm) (by positivity))

/-! ### Section 2: The moment ODE with remainder `O((N + 1)^{-(m + 1)/2})` -/

/-- A bound of order `ε ^ m` for a moment of order `m` gives a bound of order `ε ^ j` for its power
`j / m`. -/
private lemma rpow_div_le_mul_pow {I C ε : ℝ} {j m : ℕ} (hI : 0 ≤ I) (hC : 1 ≤ C) (hε : 0 ≤ ε)
    (hm : 0 < m) (hj : j ≤ m) (h : I ≤ C * ε ^ m) :
    I ^ ((j : ℝ) / (m : ℝ)) ≤ C * ε ^ j := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine (Real.rpow_le_rpow hI h (by positivity)).trans ?_
  have hpow : (ε ^ m) ^ ((j : ℝ) / m) = ε ^ j := by
    rw [← Real.rpow_natCast ε m, ← Real.rpow_mul hε, mul_div_cancel₀ _ hm'.ne', Real.rpow_natCast]
  rw [Real.mul_rpow (by positivity) (by positivity), hpow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le hC
    ((div_le_one hm').2 (Nat.cast_le.2 hj))).trans_eq (Real.rpow_one C)

/-- The two remainder bounds (2.109), at the size `ε ^ m` of the moment of order `m`, where
`ε ^ 2 = L⁻¹`. -/
private lemma abs_add_le_of_remainder_bounds {X₁ X₂ I C₁ C₂ C ε L : ℝ} {m : ℕ} (hm : 0 < m)
    (hL : 1 ≤ L) (hεL : ε ^ 2 = L⁻¹) (hε : 0 ≤ ε) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC : 1 ≤ C)
    (hI0 : 0 ≤ I) (hI : I ≤ C * ε ^ m)
    (h₁ : |X₁| ≤ C₁ / L * I ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)))
    (h₂ : |X₂| ≤ C₂ / L ^ 2 * I ^ (((m - 2 : ℕ) : ℝ) / (m : ℝ))) :
    |X₁ + X₂| ≤ (C₁ * C + C₂ * C) * ε ^ (m + 1) := by
  have hε1 : ε ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg hε two_ne_zero).1 ?_
    rw [hεL]
    exact inv_le_one_of_one_le₀ hL
  have b₁ : |X₁| ≤ C₁ * C * ε ^ (m + 1) := by
    refine (h₁.trans (mul_le_mul_of_nonneg_left (rpow_div_le_mul_pow hI0 hC hε hm (Nat.sub_le m 1)
      hI) (by positivity))).trans_eq ?_
    rw [div_eq_mul_inv, ← hεL, show m + 1 = 2 + (m - 1) by omega, pow_add]
    ring
  have b₂ : |X₂| ≤ C₂ * C * ε ^ (m + 1) := by
    refine (h₂.trans (mul_le_mul_of_nonneg_left (rpow_div_le_mul_pow hI0 hC hε hm (Nat.sub_le m 2)
      hI) (by positivity))).trans ?_
    have hL2 : C₂ / L ^ 2 = C₂ * ε ^ 4 := by
      rw [div_eq_mul_inv, ← inv_pow, ← hεL]
      ring
    rw [hL2, show C₂ * ε ^ 4 * (C * ε ^ (m - 2)) = C₂ * C * ε ^ (4 + (m - 2)) by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε hε1 (by omega)) (by positivity)
  exact (abs_add_le _ _).trans ((add_le_add b₁ b₂).trans_eq (by ring))

/-- **ODE with higher-order remainder `O((N + 1)^{-(m+1)/2})`:**
The a priori moment bound and the two remainder bounds give
`ψ_m'(s) = -(r q / (2 (N + 1))) m (m - 1) ψ_{m-2}(s) + D`
with `|D| ≤ C_rem (√(N + 1))⁻¹^{m+1}` uniformly on `s ∈ (0, 1)`. -/
private lemma exists_hasDerivAt_interpolating_centered_moment_sub_le (D : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ m : ℕ, ∃ C_rem : ℝ, 0 ≤ C_rem ∧
      ∀ (N M : ℕ) {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        ∃ D_rem : ℝ,
          HasDerivAt (fun s' => ∫ ω, (A[N, M, u, q, r](s', ω) - RS[N, M, u, q, r](s')) ^ m
              ∂interpDisorderLaw N M)
            (((m : ℝ) * ((m : ℝ) - 1) / 2 * (√((N : ℝ) + 1))⁻¹ ^ 2 * (-(r * q))) *
              (∫ ω, (A[N, M, u, q, r](s, ω) - RS[N, M, u, q, r](s)) ^ (m - 2)
                ∂interpDisorderLaw N M) + D_rem) s ∧
          |D_rem| ≤ C_rem * (√((N : ℝ) + 1))⁻¹ ^ (m + 1) := by
  obtain ⟨K₁, _, h₁⟩ := abs_interpolating_overlap_product_mul_pow_sub_one_le D
  obtain ⟨K₂, _, h₂⟩ := abs_interpolating_overlap_product_mul_pow_sub_two_le D
  obtain ⟨K₃, hK₃, h₃⟩ := integral_interpolating_centered_abs_pow_le D
  refine ⟨max (max K₁ K₂) K₃, le_max_of_le_right hK₃, fun m => ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ m
  obtain ⟨C₂, hC₂, h₂⟩ := h₂ m
  obtain ⟨C₃, hC₃, h₃⟩ := h₃ m
  refine ⟨C₁ * (C₃ + 1) + C₂ * (C₃ + 1), by positivity, ?_⟩
  intro N M s hs u hd hb hα q r hq hr
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have hα0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) := by positivity
  have hle {x : ℝ} (hx : x ≤ max (max K₁ K₂) K₃) := (mul_le_mul_of_nonneg_left hx hα0).trans hα
  obtain ⟨hq1, hr1⟩ := mem_Icc_of_rs_equations hu hα0
    (by simpa using hle (hK₃.trans (le_max_right _ _))) hq hr
  have hε2 : (√((N : ℝ) + 1))⁻¹ ^ 2 = ((N : ℝ) + 1)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  refine ⟨-(m : ℝ) / 2 * (∫ ω, RT[N, M, u, q, r](s, ω) *
        (A[N, M, u, q, r](s, ω) - RS[N, M, u, q, r](s)) ^ (m - 1) ∂interpDisorderLaw N M) +
      (m : ℝ) * ((m : ℝ) - 1) / (2 * ((N : ℝ) + 1)) * ∫ ω, RT[N, M, u, q, r](s, ω) *
        (A[N, M, u, q, r](s, ω) - RS[N, M, u, q, r](s)) ^ (m - 2) ∂interpDisorderLaw N M,
    (hasDerivAt_interpolating_centered_moment_pow (N := N) (M := M) hu hq1 hr1.1 hs
      m).congr_deriv ?_, ?_⟩
  · rw [add_comm, hε2]
    congr 2
    field_simp
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, neg_zero, zero_div, zero_mul, add_zero, abs_zero]
    positivity
  exact abs_add_le_of_remainder_bounds hm (by linarith [N.cast_nonneg (α := ℝ)]) hε2 (by positivity)
    hC₁ hC₂ (by linarith) (integral_nonneg fun _ => by positivity)
    ((h₃ N M hs' hd hb (hle (le_max_right _ _)) hq hr).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    (h₁ N M hs' hd hb (hle ((le_max_left _ _).trans (le_max_left _ _))) hq hr)
    (h₂ N M hs' hd hb (hle ((le_max_right _ _).trans (le_max_left _ _))) hq hr)

/-! ### Section 3: Main CLT theorems along the interpolation and at `s = 1` -/

/-- **Quantitative free energy moment CLT along the `s`-interpolation (`s ∈ [0, 1]`):**
Given `D` there is a `K ≥ 1`, and for every order `k` a `C ≥ 0` (both chosen before
`N, M, s, u, q, r`), such that under (2.7), `α K ≤ 1`, `(q, r)` solving (2.68), and `s ∈ [0, 1]`,
`|𝔼[(A(s) - RS(s))^k] - (√(N + 1))⁻¹^k a(k) b(s)^{k/2}| ≤ C (√(N + 1))⁻¹^{k+1}`,
where `b(s) = Var_z(log cosh(z √r)) + α Var_z(log 𝔼_ξ exp u(θ)) - r q s`. -/
theorem interpolating_free_energy_clt (D : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N M : ℕ) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        |∫ ω, (A[N, M, u, q, r](s, ω) - RS[N, M, u, q, r](s)) ^ k ∂interpDisorderLaw N M -
            (√((N : ℝ) + 1))⁻¹ ^ k * (∫ x : ℝ, x ^ k ∂γ) *
              (v₀[u, (M : ℝ) / ((N : ℝ) + 1), q, r] - r * q * s) ^ (k / 2)| ≤
          C * (√((N : ℝ) + 1))⁻¹ ^ (k + 1) := by
  obtain ⟨K, hK, h_ode⟩ := exists_hasDerivAt_interpolating_centered_moment_sub_le D
  choose! C_rem hrem h_ode using h_ode
  choose! C_dec hdec h_dec using abs_integral_interpolating_zero_pow_sub_le D
  obtain ⟨C, _, hC, hrec⟩ := exists_linear_clt_const (|D| ^ 2) (by positivity) C_rem C_dec hrem hdec
  refine ⟨K, hK, fun k => ⟨C k, hC k, ?_⟩⟩
  intro N M s hs u hd hb hα q r hq hr
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hα0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) := by positivity
  have hα1 : (M : ℝ) / ((N : ℝ) + 1) ≤ 1 := (le_mul_of_one_le_right hα0 hK).trans hα
  obtain ⟨hq1, hr1⟩ := mem_Icc_of_rs_equations hu hα0 hα1 hq hr
  have hB : |-(r * q)| ≤ |D| ^ 2 := by
    rw [abs_neg, abs_of_nonneg (mul_nonneg hr1.1 hq1.1)]
    exact (mul_le_of_le_one_right hr1.1 hq1.2).trans hr1.2
  have h := abs_sub_linear_clt_ref_le_of_ode (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) hB
    (a := fun n => ∫ x : ℝ, x ^ n ∂γ) (by simp) (by simp [integral_id_gaussianReal])
    (fun n => integral_pow_add_two_gaussianReal n) hrem hC hrec
    (ψ := fun m t => ∫ ω, (A[N, M, u, q, r](t, ω) - RS[N, M, u, q, r](t)) ^ m
      ∂interpDisorderLaw N M) (fun _ => by simp)
    (fun m => continuousOn_interpolating_centered_moment_pow (N := N) (M := M)
      hu.differentiable.continuous hu.abs_le q r m)
    (fun m t ht => h_ode m N M ht hd hb hα hq hr)
    (fun m => h_dec m N M hu.measurable (fun x => (hu.abs_le x).trans (le_abs_self D))
      ((div_le_one (by positivity)).1 hα1) hr1.2) k s hs
  rwa [neg_mul, ← sub_eq_add_neg] at h

/-- **Talagrand Theorem 2.5.3 (Central Limit Theorem for the Free Energy Moments):**
Given `D` there is a `K ≥ 1`, and for every order `k` a `C ≥ 0` (both chosen before
`N, M, u, q, r`), such that whenever `u` satisfies (2.7), `α = M / (N + 1)` satisfies `α * K ≤ 1`,
and `(q, r)` solves (2.68),
the random finite-size free energy `p_{N+1, M}(g) = (N + 1)⁻¹ log ∑_τ exp(∑_j u(S_j(g, τ)))`
satisfies
$$\left|\mathbb{E}\bigl(p_{N+1, M}(g) - F(\alpha, r, q)\bigr)^k -
  \bigl(\sqrt{N + 1}\bigr)^{-k}\,a(k)\,b^{\lfloor k / 2 \rfloor}\right|
  \le C\,\bigl(\sqrt{N + 1}\bigr)^{-(k + 1)},$$
where `a(k) = 𝔼[x^k]` for `x ~ 𝒩(0, 1)` and
$$b = \mathbb{E}\bigl(\log \cosh(z\sqrt{r})\bigr)^2 -
  \bigl(\mathbb{E}\log \cosh(z\sqrt{r})\bigr)^2 +
  \alpha\Bigl(\mathbb{E}\bigl(\log\mathbb{E}_\xi \exp u(\theta)\bigr)^2 -
    \bigl(\mathbb{E}\log\mathbb{E}_\xi \exp u(\theta)\bigr)^2\Bigr) - q r$$
with `θ = √q z + √(1 - q) ξ` (including the constraint variance term
`α Var_z(log 𝔼_ξ e^{u(θ)})` omitted in Talagrand's printed display). No sign assumption on `b` is
needed. -/
theorem perceptron_free_energy_clt (D : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N M : ℕ) {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        |∫ g : Fin M → Fin (N + 1) → ℝ,
            (((N : ℝ) + 1)⁻¹ * Real.log (∑ τ : Fin (N + 1) → ℤˣ,
                Real.exp (∑ j : Fin M,
                  u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g j i * ((τ i : ℤ) : ℝ)))) -
              perceptronRSFunctional u ((M : ℝ) / ((N : ℝ) + 1)) r q) ^ k
            ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) -
            (Real.sqrt ((N : ℝ) + 1))⁻¹ ^ k * (∫ x : ℝ, x ^ k ∂gaussianReal 0 1) *
              (((∫ z : ℝ, Real.log (Real.cosh (z * Real.sqrt r)) ^ 2 ∂gaussianReal 0 1) -
                  (∫ z : ℝ, Real.log (Real.cosh (z * Real.sqrt r)) ∂gaussianReal 0 1) ^ 2) +
                ((M : ℝ) / ((N : ℝ) + 1)) * ((∫ z : ℝ, Real.log (∫ ξ : ℝ,
                    Real.exp (u (Real.sqrt q * z + Real.sqrt (1 - q) * ξ)) ∂gaussianReal 0 1) ^ 2
                    ∂gaussianReal 0 1) -
                  (∫ z : ℝ, Real.log (∫ ξ : ℝ,
                    Real.exp (u (Real.sqrt q * z + Real.sqrt (1 - q) * ξ)) ∂gaussianReal 0 1)
                    ∂gaussianReal 0 1) ^ 2) - q * r) ^ (k / 2)| ≤
          C * (Real.sqrt ((N : ℝ) + 1))⁻¹ ^ (k + 1) := by
  obtain ⟨K, hK, h⟩ := interpolating_free_energy_clt D
  refine ⟨K, hK, fun k => ?_⟩
  obtain ⟨C, hC, h⟩ := h k
  refine ⟨C, hC, ?_⟩
  intro N M u hd hb hα q r hq hr
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have h := h N M (right_mem_Icc.2 zero_le_one) hd hb hα hq hr
  -- At `s = 1`, `A(1, ω)` depends only on `ω.1.1 = g` and `RS(1) = F(α, r, q)`.
  simp_rw [log_interpPartition_one_eq hu.measurable hu.le q r] at h
  rw [interpDisorderLaw_def, integral_prod_fun_fst_of_isProbabilityMeasure _ _
    fun gz : (Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ) => (((N : ℝ) + 1)⁻¹ *
      Real.log (∑ τ : Fin (N + 1) → ℤˣ, Real.exp (∑ j : Fin M,
        u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, gz.1 j i * ((τ i : ℤ) : ℝ)))) -
      RS[N, M, u, q, r](1)) ^ k, integral_prod_fun_fst_of_isProbabilityMeasure _ _
    fun g : Fin M → Fin (N + 1) → ℝ => (((N : ℝ) + 1)⁻¹ *
      Real.log (∑ τ : Fin (N + 1) → ℤˣ, Real.exp (∑ j : Fin M,
        u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g j i * ((τ i : ℤ) : ℝ)))) -
      RS[N, M, u, q, r](1)) ^ k] at h
  simpa only [sub_self, zero_div, zero_mul, add_zero, mul_one, mul_comm r q] using h

/-- The moment bound with the printed variance when the constraint contribution is zero
or the moment order is odd. In odd order the Gaussian reference vanishes. -/
theorem perceptron_free_energy_clt_of_constraint_var_contribution_eq_zero_or_odd (D : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N M : ℕ) {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        ((M : ℝ) / ((N : ℝ) + 1)) * ((∫ z : ℝ, Real.log (∫ ξ : ℝ,
              Real.exp (u (Real.sqrt q * z + Real.sqrt (1 - q) * ξ)) ∂gaussianReal 0 1) ^ 2
              ∂gaussianReal 0 1) -
            (∫ z : ℝ, Real.log (∫ ξ : ℝ,
              Real.exp (u (Real.sqrt q * z + Real.sqrt (1 - q) * ξ)) ∂gaussianReal 0 1)
              ∂gaussianReal 0 1) ^ 2) = 0 ∨ Odd k →
        |∫ g : Fin M → Fin (N + 1) → ℝ,
            (((N : ℝ) + 1)⁻¹ * Real.log (∑ τ : Fin (N + 1) → ℤˣ,
                Real.exp (∑ j : Fin M,
                  u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g j i * ((τ i : ℤ) : ℝ)))) -
              perceptronRSFunctional u ((M : ℝ) / ((N : ℝ) + 1)) r q) ^ k
            ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) -
            (Real.sqrt ((N : ℝ) + 1))⁻¹ ^ k * (∫ x : ℝ, x ^ k ∂gaussianReal 0 1) *
              ((∫ z : ℝ, Real.log (Real.cosh (z * Real.sqrt r)) ^ 2 ∂gaussianReal 0 1) -
                (∫ z : ℝ, Real.log (Real.cosh (z * Real.sqrt r)) ∂gaussianReal 0 1) ^ 2 -
                q * r) ^ (k / 2)| ≤
          C * (Real.sqrt ((N : ℝ) + 1))⁻¹ ^ (k + 1) := by
  obtain ⟨K, hK1, h_all⟩ := perceptron_free_energy_clt D
  refine ⟨K, hK1, ?_⟩
  intro k
  obtain ⟨C, hC0, h_clt⟩ := h_all k
  refine ⟨C, hC0, ?_⟩
  intro N M u hd hb hα q r hq hr hvar
  have h := h_clt N M hd hb hα hq hr
  rcases hvar with hvar | hk
  · rwa [hvar, add_zero] at h
  · have hz : (∫ z : ℝ, z ^ k ∂gaussianReal 0 1) = 0 :=
      Nat.eq_zero_of_odd_of_two_step_mul
        (a := fun n : ℕ => ∫ z : ℝ, z ^ n ∂gaussianReal 0 1)
        (by simp [integral_id_gaussianReal])
        (fun n => integral_pow_add_two_gaussianReal n) hk
    simpa only [hz, mul_zero, zero_mul, sub_zero] using h

end SpinGlasses
