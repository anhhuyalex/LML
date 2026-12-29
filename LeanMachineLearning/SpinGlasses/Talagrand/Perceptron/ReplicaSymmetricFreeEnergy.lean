/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.EmpiricalVarianceHighMoments
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogCoshPressure
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityEndpoint
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingHamiltonian
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.EmpiricalVariance
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingSmartPath
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.OverlapConcentration

/-!
# Convergence of the perceptron free energy to the replica-symmetric solution (Theorem 2.4.2)

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.4, Eqs. (2.74)--(2.75)
and the first proof of Theorem 2.4.2 (via the `s`-interpolating Hamiltonian).

For `N + 1` spins and `M` constraints with load `α = M / (N + 1)`, the replica-symmetric functional
(Eq. (2.74) and the three-variable functional `F(α, r, q)` before Lemma 2.4.4) is
$$F(\alpha, r, q) = -\frac{1}{2}\,r(1 - q) + \mathbb{E}\log\bigl(2\cosh(z\sqrt{r})\bigr) +
  \alpha\,\mathbb{E}\log\mathbb{E}_\xi \exp u\bigl(\sqrt{q}\,z + \sqrt{1 - q}\,\xi\bigr).$$

## Main declarations

* `SpinGlasses.perceptronRSFunctional`: the three-variable replica-symmetric functional `F(α, r, q)`
  of Eq. (2.74) and Lemma 2.4.4.
* `SpinGlasses.abs_deriv_interpolating_pressure_add_le`: uniform `O(1 / (N + 1))` bound on
  `|p'_{N+1, M, s}(u) + (r / 2)(1 - q)|` on `s ∈ (0, 1)` by combining Eq. (2.84), Eq. (2.80), and
  Lemma 2.4.3 (Eq. (2.85)).
* `SpinGlasses.abs_perceptron_pressure_sub_rs_free_energy_le`: Theorem 2.4.2 for any solution
  `(q, r)` of the fixed-point system (2.68).
* `SpinGlasses.exists_unique_rs_fixed_point_and_abs_pressure_sub_le`: unconditional source-facing
  Theorem 2.4.2 combined with Theorem 2.4.1 under a single small-load condition `α * K(D) ≤ 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

/-- **The replica-symmetric functional `F(α, r, q)` for the Gaussian binary perceptron**
(Talagrand, Eq. (2.74) and Lemma 2.4.4):
`F(α, r, q) = -(1 / 2) r (1 - q) + 𝔼 log(2 cosh(z √r)) + α 𝔼 log 𝔼_ξ exp u(√q z + √(1 - q) ξ)`.
This is a definition because it is the object evaluated in Theorem 2.4.2 and differentiated with
respect to `r`, `q`, and `α` in Lemma 2.4.4 and Eq. (2.89). -/
noncomputable def perceptronRSFunctional (u : ℝ → ℝ) (α r q : ℝ) : ℝ :=
  -(1 / 2) * r * (1 - q) +
    (∫ z : ℝ, Real.log (2 * Real.cosh (z * Real.sqrt r)) ∂gaussianReal 0 1) +
    α * ∫ z : ℝ, Real.log (∫ ξ : ℝ,
      Real.exp (u (Real.sqrt q * z + Real.sqrt (1 - q) * ξ)) ∂gaussianReal 0 1)
      ∂gaussianReal 0 1

/-- The defining formula of `perceptronRSFunctional`, for rewriting. -/
theorem perceptronRSFunctional_def (u : ℝ → ℝ) (α r q : ℝ) :
    perceptronRSFunctional u α r q =
      -(1 / 2) * r * (1 - q) +
      (∫ z : ℝ, Real.log (2 * Real.cosh (z * Real.sqrt r)) ∂gaussianReal 0 1) +
      α * ∫ z : ℝ, Real.log (∫ ξ : ℝ,
        Real.exp (u (Real.sqrt q * z + Real.sqrt (1 - q) * ξ)) ∂gaussianReal 0 1)
        ∂gaussianReal 0 1 := rfl

namespace InterpolatingNotation

/-- The value `log 𝔼_ξ exp u(√q z + √(1 - q) ξ)` of one constraint at `s = 0`, as a function of the
shared Gaussian `z`. -/
scoped notation "ψ[" u ", " q "](" z ")" =>
  Real.log (∫ ξ : ℝ, Real.exp (u (√q * z + √(1 - q) * ξ)) ∂gaussianReal 0 1)

/-- The replica-symmetric value `RS(s) = F(α, r, q) + ((1 - s) / 2) r (1 - q)` of the
`s`-interpolating pressure. -/
scoped notation "RS[" N ", " M ", " u ", " q ", " r "](" s ")" =>
  perceptronRSFunctional u ((M : ℝ) / ((N : ℝ) + 1)) r q + ((1 - s) / 2) * r * (1 - q)

end InterpolatingNotation

open scoped InterpolatingNotation

/-- Splitting `𝔼 log(2 cosh(z √r))` into `log 2 + 𝔼 log cosh(z √r)`. -/
theorem integral_log_two_cosh_sqrt_eq (r : ℝ) :
    ∫ z : ℝ, Real.log (2 * Real.cosh (z * Real.sqrt r)) ∂gaussianReal 0 1 =
      Real.log 2 + ∫ z : ℝ, Real.log (Real.cosh (z * Real.sqrt r)) ∂gaussianReal 0 1 :=
  integral_log_two_mul_cosh (f := fun z => z * Real.sqrt r)
    (by simpa [mul_comm] using integrable_log_cosh_affine_gaussianReal (Real.sqrt r) 0)

/-- Rewriting `𝔼 log(2 cosh(z √r))` as `log 2 + 𝔼 log cosh(z √r)`. -/
theorem perceptronRSFunctional_eq_log_two_add (u : ℝ → ℝ) (α r q : ℝ) :
    perceptronRSFunctional u α r q =
      -(1 / 2) * r * (1 - q) + Real.log 2 +
        (∫ z : ℝ, Real.log (Real.cosh (z * Real.sqrt r)) ∂gaussianReal 0 1) +
        α * ∫ z : ℝ, Real.log (∫ ξ : ℝ,
          Real.exp (u (Real.sqrt q * z + Real.sqrt (1 - q) * ξ)) ∂gaussianReal 0 1)
          ∂gaussianReal 0 1 := by
  simp only [perceptronRSFunctional_def]
  rw [integral_log_two_cosh_sqrt_eq]
  ring

/-- A solution `(q, r)` of the replica-symmetric system (2.68) with a load `0 ≤ α ≤ 1` satisfies
`0 ≤ q ≤ 1` and `0 ≤ r ≤ D²`, where `D` bounds `u` and `u'`. -/
theorem mem_Icc_of_rs_equations {u : ℝ → ℝ} {D D₂ : ℝ} (hu : SmartPathPotential₂ u D D D₂)
    {α q r : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hq : q = ∫ z : ℝ, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (hr : r = α * perceptronRhat u q) :
    q ∈ Icc (0 : ℝ) 1 ∧ r ∈ Icc (0 : ℝ) (|D| ^ 2) := by
  have h := rhat_mem_Icc hu.abs_deriv_le_abs q
    (fun z => integrable_exp_comp_sqrt_mul_add_sqrt_one_sub_mul hu.measurable hu.le_abs q z)
  refine ⟨hq ▸ integral_tanh_sq_sqrt_mem_Icc r, hr ▸ ⟨mul_nonneg hα0 h.1, ?_⟩⟩
  exact (mul_le_of_le_one_left h.1 hα1).trans h.2

/-- At zero interpolation time the centered free energy is a sum of two centered averages. -/
lemma sub_rs_interpolating_zero_eq
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (q r : ℝ) (ω : InterpDisorder N M) :
    A[N, M, u, q, r](0, ω) - RS[N, M, u, q, r](0) =
      ((N : ℝ) + 1)⁻¹ * (∑ i : Fin (N + 1), (Real.log (Real.cosh (ω.2 i * √r)) -
          ∫ z, Real.log (Real.cosh (z * √r)) ∂gaussianReal 0 1)) +
        ((N : ℝ) + 1)⁻¹ * (∑ j : Fin M, (ψ[u, q](ω.1.2 j) -
          ∫ z, ψ[u, q](z) ∂gaussianReal 0 1)) := by
  rw [log_interpPartition_zero_eq hu hB q r ω, perceptronRSFunctional_eq_log_two_add,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  generalize ∑ i, Real.log (Real.cosh (ω.2 i * √r)) = X
  generalize ∫ z, Real.log (Real.cosh (z * √r)) ∂gaussianReal 0 1 = I
  field_simp
  ring

/-- **Uniform `O(1 / (N + 1))` bound on `|p'_{N+1, M, s}(u) + (r / 2)(1 - q)|` along `s ∈ (0, 1)`.**
Combines Cauchy-Schwarz Eq. (2.84) (`abs_deriv_interpolating_pressure_add_le_cauchy_schwarz`),
overlap concentration Eq. (2.80) (`integral_interpolating_overlap_sub_sq_le`), and Lemma 2.4.3
Eq. (2.85) (`integral_interpolating_deriv_empirical_variance_le`). -/
theorem abs_deriv_interpolating_pressure_add_le (D : ℝ) :
    ∃ K L_der : ℝ, 0 ≤ K ∧ 0 ≤ L_der ∧
      ∀ (N M : ℕ) {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        ∃ d, HasDerivAt (fun s' => p[N, M, u, q, r](s')) d s ∧
          |d + (r / 2) * (1 - q)| ≤ L_der / ((N : ℝ) + 1) := by
  obtain ⟨K_ov, L_ov, hKov0, hLov0, h_ov⟩ := integral_interpolating_overlap_sub_sq_le D
  obtain ⟨K_var, L_var, hKvar0, hLvar0, h_var⟩ :=
    integral_interpolating_deriv_empirical_variance_le D
  refine ⟨max K_ov K_var, (1 / 2) * (Real.sqrt L_ov * Real.sqrt L_var),
    le_max_of_le_left hKov0, by positivity, ?_⟩
  intro N M s hs u hd hb hα q r hq hr
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hα0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) := by positivity
  have hq_mem : q ∈ Icc (0 : ℝ) 1 := by rw [hq]; exact integral_tanh_sq_sqrt_mem_Icc r
  have hr0 : 0 ≤ r := by rw [hr]; exact mul_nonneg hα0 (perceptronRhat_nonneg u q)
  have hs_cc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  obtain ⟨d, hd_p, hcs⟩ :=
    abs_deriv_interpolating_pressure_add_le_cauchy_schwarz (N := N) (M := M) hu hq_mem hr0 hs
  refine ⟨d, hd_p, hcs.trans ?_⟩
  have hL : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hroot {X L : ℝ} (hL0 : 0 ≤ L) (hX : X ≤ L / ((N : ℝ) + 1)) :
      X ^ (1 / (2 : ℝ)) ≤ Real.sqrt L / Real.sqrt ((N : ℝ) + 1) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_div hL0]
    exact Real.sqrt_le_sqrt hX
  have h1 := hroot hLov0 (h_ov N M hs_cc hd hb
    ((mul_le_mul_of_nonneg_left (le_max_left K_ov K_var) hα0).trans hα) hq hr)
  have h2 := hroot hLvar0 (h_var N M hs_cc hd hb
    ((mul_le_mul_of_nonneg_left (le_max_right K_ov K_var) hα0).trans hα) hq hr)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (Real.rpow_nonneg (integral_nonneg fun _ =>
    integral_nonneg fun _ => sq_nonneg _) _) (by positivity)) (by norm_num)).trans_eq ?_
  rw [div_mul_div_comm, Real.mul_self_sqrt hL.le]
  exact (mul_div_assoc _ _ _).symm

/-- **Talagrand Theorem 2.4.2 (for any solution `(q, r)` of (2.68)):**
Given `D ∈ ℝ`, there exist constants `K(D) ≥ 0` and `C(D) ≥ 0` (chosen before `N, M, u, q, r`) such
that whenever `u` satisfies (2.7), `α = M / (N + 1)` satisfies `α * K(D) ≤ 1`, and `(q, r)` solves
(2.68), the finite-size perceptron pressure `p_{N+1, M}(u)` satisfies
`|p_{N+1, M}(u) - F(α, r, q)| ≤ C(D) / (N + 1)` for every `N, M : ℕ`. -/
theorem abs_perceptron_pressure_sub_rs_free_energy_le (D : ℝ) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧
      ∀ (N M : ℕ) {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
          q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
          r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
          |((N : ℝ) + 1)⁻¹ * ∫ g : Fin M → Fin (N + 1) → ℝ,
              Real.log (∑ τ : Fin (N + 1) → ℤˣ, Real.exp (∑ k : Fin M,
                u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ))))
              ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) -
            perceptronRSFunctional u ((M : ℝ) / ((N : ℝ) + 1)) r q| ≤ C / ((N : ℝ) + 1) := by
  obtain ⟨K, C, hK0, hC0, h_der⟩ := abs_deriv_interpolating_pressure_add_le D
  refine ⟨K, C, hK0, hC0, ?_⟩
  intro N M u hd hb hα q r hq hr
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  let φ (s : ℝ) : ℝ := p[N, M, u, q, r](s) + s * ((r / 2) * (1 - q))
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    (continuousOn_interpolating_pressure hu.continuous hu.abs_le q r).add
      (continuousOn_id.mul continuousOn_const)
  have hφ_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ d', HasDerivAt φ d' s ∧ |d'| ≤ C / ((N : ℝ) + 1) := by
    intro s hs
    obtain ⟨d, hd_p, hbd⟩ := h_der N M hs hd hb hα hq hr
    exact ⟨d + (r / 2) * (1 - q), hd_p.add (((hasDerivAt_id s).mul_const
      ((r / 2) * (1 - q))).congr_deriv (one_mul ((r / 2) * (1 - q)))), hbd⟩
  have hinc : |φ 1 - φ 0| ≤ C / ((N : ℝ) + 1) := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
      norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hφ_cont hφ_deriv
        (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  refine (le_of_eq ?_).trans hinc
  dsimp only [φ]
  rw [interpolating_pressure_one_eq hu.measurable hu.le,
    interpolating_pressure_zero_eq hu.measurable hu.abs_le, perceptronRSFunctional_eq_log_two_add]
  congr 1
  ring

/-- **Talagrand Theorem 2.4.2 combined with Theorem 2.4.1 (unconditional source-facing theorem):**
Given `D ∈ ℝ`, there exist constants `K(D) ≥ 0` and `C(D) ≥ 0` (chosen before `N, M, u`) such that
whenever `u` satisfies (2.7) and `α = M / (N + 1)` satisfies `α * K(D) ≤ 1`, the replica-symmetric
system (2.68) has a unique solution `(q, r) ∈ ℝ × ℝ` and the finite-size perceptron pressure
satisfies `|p_{N+1, M}(u) - p(u)| ≤ C(D) / (N + 1)`. -/
theorem exists_unique_rs_fixed_point_and_abs_pressure_sub_le (D : ℝ) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧
      ∀ (N M : ℕ) {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        (∃! p : ℝ × ℝ,
          p.1 = (∫ z : ℝ, Real.tanh (z * Real.sqrt p.2) ^ 2 ∂gaussianReal 0 1) ∧
            p.2 = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u p.1) ∧
          ∀ p : ℝ × ℝ,
            p.1 = (∫ z : ℝ, Real.tanh (z * Real.sqrt p.2) ^ 2 ∂gaussianReal 0 1) ∧
              p.2 = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u p.1 →
            |((N : ℝ) + 1)⁻¹ * ∫ g : Fin M → Fin (N + 1) → ℝ,
                Real.log (∑ τ : Fin (N + 1) → ℤˣ, Real.exp (∑ k : Fin M,
                  u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ))))
                ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) -
              perceptronRSFunctional u ((M : ℝ) / ((N : ℝ) + 1)) p.2 p.1| ≤ C / ((N : ℝ) + 1) := by
  obtain ⟨K₁, _, hK₁0, _, h_thm1⟩ := exists_unique_rs_fixed_point_and_overlap_sub_sq_le D
  obtain ⟨K₂, C, hK₂0, hC0, h_thm2⟩ := abs_perceptron_pressure_sub_rs_free_energy_le D
  refine ⟨max K₁ K₂, C, le_max_of_le_left hK₁0, hC0, ?_⟩
  intro N M u hd hb hα
  have hα0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) := by positivity
  obtain ⟨hex, -⟩ := h_thm1 N M hd hb
    ((mul_le_mul_of_nonneg_left (le_max_left K₁ K₂) hα0).trans hα)
  exact ⟨hex, fun p hp => h_thm2 N M hd hb
    ((mul_le_mul_of_nonneg_left (le_max_right K₁ K₂) hα0).trans hα) hp.1 hp.2⟩

end SpinGlasses
