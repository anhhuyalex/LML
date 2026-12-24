/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Binomial
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintFieldPowerIBP
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.EmpiricalVarianceHighMoments
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ExternalFieldPowerIBP
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.OverlapHighMoments

/-!
# The derivative of the centered moments of the free energy along `s`

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.5, proof of Theorem
2.5.3, Eqs. (2.107)--(2.109).

For `N + 1` spins and `M` constraints with load `α = M / (N + 1)`, let
$$A(s, \omega) = \frac{1}{N + 1}\,\log \int_{\Sigma_{N+1} \times \mathbb{R}^M}
  \exp\bigl(E_s(s, \omega, x)\bigr)\,\mathrm{d}\mu_s(x),$$
$$\mathrm{RS}(s) = \mathrm{perceptronRSFunctional}(u, \alpha, r, q) +
  \frac{1 - s}{2}\,r(1 - q), \qquad V(s, \omega) = A(s, \omega) - \mathrm{RS}(s).$$

## Main declarations

* `SpinGlasses.hasDerivAt_interpolating_centered_moment_pow`: Eqs. (2.107)--(2.108), differentiating
  `s' ↦ 𝔼[(A(s', ω) - RS(s'))^k]` on `s ∈ (0, 1)` into `VII + VIII + IX` under free `(q, r)`
  (`q ∈ [0, 1]`, `r ≥ 0`, `SmartPathPotential₂`).
* `SpinGlasses.abs_interpolating_overlap_product_mul_pow_sub_one_le` and
  `SpinGlasses.abs_interpolating_overlap_product_mul_pow_sub_two_le`:
  Eq. (2.109), bounding `|VII|` and `|VIII|` uniformly in `s ∈ [0, 1]` via Hölder and
  Theorems 2.5.1--2.5.2.

The integrations by parts are in `ExternalFieldPowerIBP.lean` and `ConstraintFieldPowerIBP.lean`,
the moments of the free energy in `LogPartitionPowerMoments.lean`.

The differential inequality Eq. (2.110) and the a priori Grönwall bound
`integral_interpolating_centered_abs_pow_le` are in
`FreeEnergyGronwall.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

/-! ### The regrouped derivative, Eqs. (2.107) and (2.108) -/

private theorem integral_interpolating_fixed_center_deriv_split
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    (q r a : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (m : ℕ) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let S_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (k : Fin M) : ℝ :=
      Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k)
    let S'_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (k : Fin M) : ℝ :=
      (1 / (2 * Real.sqrt s)) *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) -
        (1 / (2 * Real.sqrt (1 - s))) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k)
    let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (S_fn ω x k)) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    let A (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
      ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s ω x) ∂μ_s)
    ∫ ω, (∫ x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
        ((∑ k : Fin M, S'_fn ω x k * deriv u (S_fn ω x k)) -
          (1 / (2 * Real.sqrt (1 - s))) *
            ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r)
        ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m ∂P =
      (∑ k : Fin M, ∫ ω,
        (∫ x, S'_fn ω x k * deriv u (S_fn ω x k) ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m ∂P) -
      ∫ ω, (∫ x, (1 / (2 * Real.sqrt (1 - s))) *
          (∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r)
          ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m ∂P := by
  intro P_g P_z P_z' P μ_s S_fn S'_fn E_s A
  have hEm_joint := measurable_interpEnergy_joint (L := N + 1) (M := M) hu.measurable s q r
  have hprob_ω (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
      IsProbabilityMeasure (μ_s.tilted (E_s ω)) :=
    isProbabilityMeasure_tilted_interpEnergy (L := N + 1) hu.measurable (fun x => hu.le x) s q r ω
  have hA_mem (p : ℕ) : MemLp (fun ω => A ω - a) ((p : ℕ) : ℝ≥0) P :=
    (memLp_interp_log_partition_and_deriv (N := N) (M := M) hu.measurable hu.abs_le (D₁ := D₁)
      q r a 1 hs0 ((p : ℕ) : ℝ≥0)).2.2
  have hS'_in_pt (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
      (k : Fin M) :
      Integrable (fun x => S'_fn ω x k * deriv u (S_fn ω x k)) (μ_s.tilted (E_s ω)) :=
    integrable_interp_field_deriv_gibbs hu q r s k ω
  have hext_in_pt (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
      Integrable (fun x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ) =>
        (1 / (2 * Real.sqrt (1 - s))) *
          ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r)
        (μ_s.tilted (E_s ω)) := by
    have := hprob_ω ω
    exact Integrable.of_bound (by fun_prop)
      ((1 / (2 * Real.sqrt (1 - s))) * ∑ i : Fin (N + 1), |ω.2 i| * Real.sqrt r)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul (1 / (2 * Real.sqrt (1 - s))),
          abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_mul, abs_unit_intCast, one_mul,
            abs_of_nonneg (Real.sqrt_nonneg _)]))
  have hS'_in_P (k : Fin M) :
      Integrable (fun ω =>
        (∫ x, S'_fn ω x k * deriv u (S_fn ω x k) ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m) P :=
    MemLp.integrable_mul_pow
      (memLp_two_interp_field_deriv_gibbs (N := N) (M := M) hu q r s k)
      m (hA_mem (2 * m))
  have hext_in_P :
      Integrable (fun ω => (∫ x, (1 / (2 * Real.sqrt (1 - s))) *
        (∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r)
        ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m) P := by
    have hg_e : Measurable fun p :
        (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
          ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) =>
        (1 / (2 * Real.sqrt (1 - s))) *
          ∑ i : Fin (N + 1), ((p.2.1 i : ℤ) : ℝ) * p.1.2 i * Real.sqrt r := by
      refine (Finset.measurable_sum _ fun i _ => ?_).const_mul _
      exact ((measurable_units_cast.comp ((measurable_pi_apply i).comp
          (measurable_fst.comp measurable_snd))).mul
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))).mul_const _
    have hm_e : Measurable fun ω => ∫ x, (1 / (2 * Real.sqrt (1 - s))) *
        (∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r) ∂(μ_s.tilted (E_s ω)) :=
      measurable_integral_tilted_dep hEm_joint hg_e
    have hdom_e : MemLp
        (fun ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ) =>
          (1 / (2 * Real.sqrt (1 - s))) * ∑ i : Fin (N + 1), |ω.2 i| * Real.sqrt r) 2 P :=
      (memLp_finsetSum Finset.univ fun i _ =>
        (memLp_abs_snd_interpDisorder N M i 2).mul_const _).const_mul _
    have hext_L2 : MemLp (fun ω => ∫ x, (1 / (2 * Real.sqrt (1 - s))) *
        (∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r)
        ∂(μ_s.tilted (E_s ω))) 2 P := by
      refine hdom_e.mono' hm_e.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      have := hprob_ω ω
      rw [Real.norm_eq_abs]
      exact abs_integral_le_of_forall_abs_le _ fun x => by
        rw [abs_mul (1 / (2 * Real.sqrt (1 - s))), abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
            rw [abs_mul, abs_mul, abs_unit_intCast, one_mul,
              abs_of_nonneg (Real.sqrt_nonneg _)]))
          (by positivity)
    exact MemLp.integrable_mul_pow hext_L2 m (hA_mem (2 * m))
  have hpt (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
      (∫ x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
        ((∑ k : Fin M, S'_fn ω x k * deriv u (S_fn ω x k)) -
          (1 / (2 * Real.sqrt (1 - s))) *
            ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r)
        ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m =
      (∑ k : Fin M,
        (∫ x, S'_fn ω x k * deriv u (S_fn ω x k) ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m) -
      (∫ x, (1 / (2 * Real.sqrt (1 - s))) *
        (∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r)
        ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m := by
    rw [integral_sub (integrable_finsetSum _ fun k _ => hS'_in_pt ω k) (hext_in_pt ω),
      integral_finsetSum _ fun k _ => hS'_in_pt ω k, sub_mul, Finset.sum_mul]
  simp_rw [hpt]
  rw [integral_sub (integrable_finsetSum _ fun k _ => hS'_in_P k) hext_in_P,
    integral_finsetSum _ fun k _ => hS'_in_P k]

private lemma regroup_fixed_center_ibp_terms
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (r a : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (m : ℕ) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let S_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (j : Fin M) : ℝ :=
      Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j)
    let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ j : Fin M, u (S_fn ω x j)) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    let A (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
      ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s ω x) ∂μ_s)
    ((m + 1 : ℕ) : ℝ) *
      (((N : ℝ) + 1)⁻¹ *
        (∑ j : Fin M, (1 / 2) * ∫ ω,
          (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
            ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
              deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j)
            ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) *
          ((m : ℝ) * ((N : ℝ) + 1)⁻¹ * (A ω - a) ^ (m - 1) - (A ω - a) ^ m) ∂P) -
      (r / 2) * ∫ ω,
        ((1 - ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
            (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ))
            ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) * (A ω - a) ^ m +
          (m : ℝ) * ((N : ℝ) + 1)⁻¹ *
            (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
              (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ))
              ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) *
            (A ω - a) ^ (m - 1)) ∂P) =
    -(((m + 1 : ℕ) : ℝ) / 2) * ∫ ω,
        (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
          ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
            ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
              deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j)) - r)
          ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) *
        (A ω - a) ^ m ∂P +
      (((m + 1 : ℕ) : ℝ) * (m : ℝ) / (2 * ((N : ℝ) + 1))) * ∫ ω,
        (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
          ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
            ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
              deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j)) - r)
          ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) *
        (A ω - a) ^ (m - 1) ∂P -
      (((m + 1 : ℕ) : ℝ) * r * (1 - q) / 2) * ∫ ω, (A ω - a) ^ m ∂P -
      (r * q / (2 * ((N : ℝ) + 1)) * ((m + 1 : ℕ) : ℝ) * (m : ℝ)) *
        ∫ ω, (A ω - a) ^ (m - 1) ∂P := by
  intro P_g P_z P_z' P μ_s S_fn E_s A
  have hEm_joint := measurable_interpEnergy_joint (L := N + 1) (M := M) hu.measurable s q r
  have hprob_ω (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
      IsProbabilityMeasure (μ_s.tilted (E_s ω)) :=
    isProbabilityMeasure_tilted_interpEnergy (L := N + 1) hu.measurable (fun x => hu.le x) s q r ω
  have hA_mem (p : ℕ) : MemLp (fun ω => A ω - a) ((p : ℕ) : ℝ≥0) P :=
    (memLp_interp_log_partition_and_deriv (N := N) (M := M) hu.measurable hu.abs_le (D₁ := D₁)
      q r a 1 hs0 ((p : ℕ) : ℝ≥0)).2.2
  have hApow_int (p : ℕ) : Integrable (fun ω => (A ω - a) ^ p) P :=
    MemLp.integrable_pow (m := p) (hA_mem p)
  let R_obs (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
    ((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)
  have hR_obs_m : Measurable R_obs := by
    refine (Finset.measurable_sum _ fun i _ => ?_).const_mul _
    exact (measurable_units_cast.comp ((measurable_pi_apply i).comp
        (measurable_fst.comp (measurable_pi_apply 0)))).mul
      (measurable_units_cast.comp ((measurable_pi_apply i).comp
        (measurable_fst.comp (measurable_pi_apply 1))))
  have hR_obs_bd (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : |R_obs σ| ≤ 1 := by
    dsimp only [R_obs]
    rw [abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
    have hs_b : |∑ i : Fin (N + 1), (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)| ≤
        (N : ℝ) + 1 :=
      ((Finset.abs_sum_le_card_mul_of_abs_le _ (C := 1) fun i => by
        rw [abs_mul, abs_unit_intCast, abs_unit_intCast, mul_one]).trans_eq
          (by simp))
    exact (inv_mul_le_iff₀ (by positivity)).2 (by linarith)
  let Q_j (j : Fin M) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
    ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
      (R_obs σ - q) * deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j)
      ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))
  have hQj_m (j : Fin M) : Measurable (Q_j j) := by
    let G_j (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (R_obs σ - q) * deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j)
    have hGm : Measurable fun p :
        (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
          (Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) => G_j p.1 p.2 :=
      (((hR_obs_m.comp measurable_snd).sub_const q).mul
        ((measurable_deriv u).comp
          (measurable_interpField_replica_joint (L := N + 1) (M := M) s q j 0))).mul
        ((measurable_deriv u).comp
          (measurable_interpField_replica_joint (L := N + 1) (M := M) s q j 1))
    exact measurable_integral_pi_tilted (μ := μ_s) (E := E_s) (G := G_j) hEm_joint hGm
  have hQj_bd (j : Fin M) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
      |Q_j j ω| ≤ 2 * |D₁| ^ 2 := by
    have := hprob_ω ω
    exact abs_integral_le_of_forall_abs_le _ fun σ => by
      rw [abs_mul, abs_mul, sq]
      have hd_ov := abs_spin_overlap_sub_le_two hq (σ 0).1 (σ 1).1
      calc _ ≤ 2 * |D₁| * |D₁| :=
            mul_le_mul (mul_le_mul hd_ov (hu.abs_deriv_le_abs _)
              (abs_nonneg _) zero_le_two) (hu.abs_deriv_le_abs _)
              (abs_nonneg _) (by positivity)
        _ = 2 * (|D₁| * |D₁|) := by ring
  have hQj_L2 (j : Fin M) : MemLp (Q_j j) 2 P :=
    MemLp.of_bound (hQj_m j).aestronglyMeasurable (2 * |D₁| ^ 2)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hQj_bd j ω)
  let Q_ov (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
    ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
      R_obs σ ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))
  have hQov_m : Measurable Q_ov := by
    let G_ov (_ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ := R_obs σ
    exact measurable_integral_pi_tilted (μ := μ_s) (E := E_s) (G := G_ov) hEm_joint
      (hR_obs_m.comp measurable_snd)
  have hQov_bd (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
      |Q_ov ω| ≤ 1 := by
    have := hprob_ω ω
    exact abs_integral_le_of_forall_abs_le _ hR_obs_bd
  have hQov_L2 : MemLp Q_ov 2 P :=
    MemLp.of_bound hQov_m.aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hQov_bd ω)
  let Q_ab (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
    ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
      (R_obs σ - q) *
        ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
          deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j)) - r)
      ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))
  have hQab_eq (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
      Q_ab ω = ((N : ℝ) + 1)⁻¹ * (∑ j : Fin M, Q_j j ω) - r * (Q_ov ω - q) := by
    have := hprob_ω ω
    have hj_in (j : Fin M) : Integrable
        (fun σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ) =>
          (R_obs σ - q) * deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j))
        (Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) := by
      have hS_l (l : Fin 2) : Measurable fun σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ) =>
          S_fn ω (σ l) j := by dsimp only [S_fn]; fun_prop
      exact Integrable.of_bound
        (((hR_obs_m.sub_const q).mul ((measurable_deriv u).comp (hS_l 0))).mul
          ((measurable_deriv u).comp (hS_l 1))).aestronglyMeasurable
        (2 * |D₁| ^ 2) (ae_of_all _ fun σ => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, sq]
          have hd_ov := abs_spin_overlap_sub_le_two hq (σ 0).1 (σ 1).1
          calc _ ≤ 2 * |D₁| * |D₁| :=
                mul_le_mul (mul_le_mul hd_ov (hu.abs_deriv_le_abs _)
                  (abs_nonneg _) zero_le_two) (hu.abs_deriv_le_abs _)
                  (abs_nonneg _) (by positivity)
            _ = 2 * (|D₁| * |D₁|) := by ring)
    have hov_in : Integrable R_obs (Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) :=
      Integrable.of_bound hR_obs_m.aestronglyMeasurable 1
        (ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact hR_obs_bd σ)
    have hpt (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) :
        (R_obs σ - q) *
          ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
            deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j)) - r) =
        ((N : ℝ) + 1)⁻¹ *
          (∑ j : Fin M, (R_obs σ - q) * deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j)) -
        r * (R_obs σ - q) := by
      rw [mul_sub, ← mul_assoc, mul_comm (R_obs σ - q) (((N : ℝ) + 1)⁻¹), mul_assoc,
        Finset.mul_sum]
      refine congrArg₂ (· - ·)
        (congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)) (mul_comm _ _)
    dsimp only [Q_ab]
    simp_rw [hpt]
    rw [integral_sub (f := fun σ => ((N : ℝ) + 1)⁻¹ *
          ∑ j : Fin M, (R_obs σ - q) * deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j))
        (g := fun σ => r * (R_obs σ - q))
        ((integrable_finsetSum _ fun j _ => hj_in j).const_mul _)
        ((hov_in.sub (integrable_const q)).const_mul r),
      integral_const_mul, integral_finsetSum _ fun j _ => hj_in j,
      integral_const_mul, integral_sub (f := R_obs) (g := fun _ => q) hov_in (integrable_const q),
      integral_const, probReal_univ, one_smul]
  have hQab_L2 : MemLp Q_ab 2 P := by
    rw [funext hQab_eq]
    exact ((memLp_finsetSum Finset.univ fun j _ => hQj_L2 j).const_mul _).sub
      ((hQov_L2.sub (memLp_const q)).const_mul r)
  have hint_Qj (j : Fin M) (p : ℕ) : Integrable (fun ω => Q_j j ω * (A ω - a) ^ p) P :=
    MemLp.integrable_mul_pow (hQj_L2 j) p (hA_mem (2 * p))
  have hint_Qov (p : ℕ) : Integrable (fun ω => Q_ov ω * (A ω - a) ^ p) P :=
    MemLp.integrable_mul_pow hQov_L2 p (hA_mem (2 * p))
  have hsum_j :
      (∑ j : Fin M, (1 / 2) * ∫ ω, Q_j j ω *
        ((m : ℝ) * ((N : ℝ) + 1)⁻¹ * (A ω - a) ^ (m - 1) - (A ω - a) ^ m) ∂P) =
      (1 / 2) * ((m : ℝ) * ((N : ℝ) + 1)⁻¹ *
        (∑ j : Fin M, ∫ ω, Q_j j ω * (A ω - a) ^ (m - 1) ∂P) -
        ∑ j : Fin M, ∫ ω, Q_j j ω * (A ω - a) ^ m ∂P) := by
    have hj (j : Fin M) :
        ∫ ω, Q_j j ω * ((m : ℝ) * ((N : ℝ) + 1)⁻¹ * (A ω - a) ^ (m - 1) - (A ω - a) ^ m) ∂P =
        (m : ℝ) * ((N : ℝ) + 1)⁻¹ * (∫ ω, Q_j j ω * (A ω - a) ^ (m - 1) ∂P) -
          ∫ ω, Q_j j ω * (A ω - a) ^ m ∂P := by
      have hpt (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
          Q_j j ω * ((m : ℝ) * ((N : ℝ) + 1)⁻¹ * (A ω - a) ^ (m - 1) - (A ω - a) ^ m) =
          (m : ℝ) * ((N : ℝ) + 1)⁻¹ * (Q_j j ω * (A ω - a) ^ (m - 1)) -
            Q_j j ω * (A ω - a) ^ m := by ring
      simp_rw [hpt]
      rw [integral_sub ((hint_Qj j (m - 1)).const_mul _) (hint_Qj j m), integral_const_mul]
    simp_rw [hj, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hext_split :
      (∫ ω, ((1 - Q_ov ω) * (A ω - a) ^ m +
        (m : ℝ) * ((N : ℝ) + 1)⁻¹ * Q_ov ω * (A ω - a) ^ (m - 1)) ∂P) =
      (∫ ω, (A ω - a) ^ m ∂P) - (∫ ω, Q_ov ω * (A ω - a) ^ m ∂P) +
        (m : ℝ) * ((N : ℝ) + 1)⁻¹ * ∫ ω, Q_ov ω * (A ω - a) ^ (m - 1) ∂P := by
    have hpt (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
        (1 - Q_ov ω) * (A ω - a) ^ m +
          (m : ℝ) * ((N : ℝ) + 1)⁻¹ * Q_ov ω * (A ω - a) ^ (m - 1) =
        ((A ω - a) ^ m - Q_ov ω * (A ω - a) ^ m) +
          (m : ℝ) * ((N : ℝ) + 1)⁻¹ * (Q_ov ω * (A ω - a) ^ (m - 1)) := by ring
    simp_rw [hpt]
    rw [integral_add (f := fun ω => (A ω - a) ^ m - Q_ov ω * (A ω - a) ^ m)
        (g := fun ω => (m : ℝ) * ((N : ℝ) + 1)⁻¹ * (Q_ov ω * (A ω - a) ^ (m - 1)))
        ((hApow_int m).sub (hint_Qov m)) ((hint_Qov (m - 1)).const_mul _),
      integral_sub (f := fun ω => (A ω - a) ^ m) (g := fun ω => Q_ov ω * (A ω - a) ^ m)
        (hApow_int m) (hint_Qov m),
      integral_const_mul]
  have hQab_int (p : ℕ) :
      ∫ ω, Q_ab ω * (A ω - a) ^ p ∂P =
        ((N : ℝ) + 1)⁻¹ * (∑ j : Fin M, ∫ ω, Q_j j ω * (A ω - a) ^ p ∂P) -
          r * ((∫ ω, Q_ov ω * (A ω - a) ^ p ∂P) - q * ∫ ω, (A ω - a) ^ p ∂P) := by
    have hpt (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
        Q_ab ω * (A ω - a) ^ p =
        ((N : ℝ) + 1)⁻¹ * (∑ j : Fin M, Q_j j ω * (A ω - a) ^ p) -
          r * (Q_ov ω * (A ω - a) ^ p - q * (A ω - a) ^ p) := by
      rw [hQab_eq ω, sub_mul, mul_assoc, Finset.sum_mul]
      congr 1; ring
    simp_rw [hpt]
    rw [integral_sub (f := fun ω => ((N : ℝ) + 1)⁻¹ * ∑ j : Fin M, Q_j j ω * (A ω - a) ^ p)
        (g := fun ω => r * (Q_ov ω * (A ω - a) ^ p - q * (A ω - a) ^ p))
        ((integrable_finsetSum _ fun j _ => hint_Qj j p).const_mul _)
        (((hint_Qov p).sub ((hApow_int p).const_mul q)).const_mul r),
      integral_const_mul, integral_finsetSum _ fun j _ => hint_Qj j p,
      integral_const_mul,
      integral_sub (f := fun ω => Q_ov ω * (A ω - a) ^ p)
        (g := fun ω => q * (A ω - a) ^ p) (hint_Qov p) ((hApow_int p).const_mul q),
      integral_const_mul]
  change ((m + 1 : ℕ) : ℝ) *
      (((N : ℝ) + 1)⁻¹ *
        (∑ j : Fin M, (1 / 2) * ∫ ω, Q_j j ω *
          ((m : ℝ) * ((N : ℝ) + 1)⁻¹ * (A ω - a) ^ (m - 1) - (A ω - a) ^ m) ∂P) -
      (r / 2) * ∫ ω, ((1 - Q_ov ω) * (A ω - a) ^ m +
        (m : ℝ) * ((N : ℝ) + 1)⁻¹ * Q_ov ω * (A ω - a) ^ (m - 1)) ∂P) =
    -(((m + 1 : ℕ) : ℝ) / 2) * (∫ ω, Q_ab ω * (A ω - a) ^ m ∂P) +
      (((m + 1 : ℕ) : ℝ) * (m : ℝ) / (2 * ((N : ℝ) + 1))) *
        (∫ ω, Q_ab ω * (A ω - a) ^ (m - 1) ∂P) -
      (((m + 1 : ℕ) : ℝ) * r * (1 - q) / 2) * (∫ ω, (A ω - a) ^ m ∂P) -
      (r * q / (2 * ((N : ℝ) + 1)) * ((m + 1 : ℕ) : ℝ) * (m : ℝ)) *
        ∫ ω, (A ω - a) ^ (m - 1) ∂P
  rw [hsum_j, hext_split, hQab_int m, hQab_int (m - 1)]
  have hL : ((N : ℝ) + 1) ≠ 0 := by positivity
  generalize (∑ j : Fin M, ∫ ω, Q_j j ω * (A ω - a) ^ m ∂P) = SJ_m
  generalize (∑ j : Fin M, ∫ ω, Q_j j ω * (A ω - a) ^ (m - 1) ∂P) = SJ_m1
  generalize (∫ ω, Q_ov ω * (A ω - a) ^ m ∂P) = SO_m
  generalize (∫ ω, Q_ov ω * (A ω - a) ^ (m - 1) ∂P) = SO_m1
  generalize (∫ ω, (A ω - a) ^ m ∂P) = SA_m
  generalize (∫ ω, (A ω - a) ^ (m - 1) ∂P) = SA_m1
  field_simp
  ring

private theorem hasDerivAt_interpolating_fixed_center_pow_regrouped
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r) (a : ℝ)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let S_fn (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (j : Fin M) : ℝ :=
      Real.sqrt s' * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s') * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j)
    let E_s (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ j : Fin M, u (S_fn s' ω x j)) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s') * ω.2 i * Real.sqrt r
    let A (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
      ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s s' ω x) ∂μ_s)
    HasDerivAt (fun s' => ∫ ω, (A s' ω - a) ^ m ∂P)
      (-((m : ℝ) / 2) * ∫ ω,
          (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
            ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
              ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
                deriv u (S_fn s ω (σ 0) j) * deriv u (S_fn s ω (σ 1) j)) - r)
            ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s s ω))) *
          (A s ω - a) ^ (m - 1) ∂P +
        ((m : ℝ) * ((m : ℝ) - 1) / (2 * ((N : ℝ) + 1))) * ∫ ω,
          (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
            ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
              ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
                deriv u (S_fn s ω (σ 0) j) * deriv u (S_fn s ω (σ 1) j)) - r)
            ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s s ω))) *
          (A s ω - a) ^ (m - 2) ∂P -
        ((m : ℝ) * r * (1 - q) / 2) * ∫ ω, (A s ω - a) ^ (m - 1) ∂P -
        (r * q / (2 * ((N : ℝ) + 1)) * (m : ℝ) * ((m : ℝ) - 1)) *
          ∫ ω, (A s ω - a) ^ (m - 2) ∂P) s := by
  intro P_g P_z P_z' P μ_s S_fn E_s A
  have hd_raw := hasDerivAt_interpolating_fixed_center_pow_raw (N := N) (M := M)
    hu.differentiable hu.abs_le hu.abs_deriv_le q r a hs m
  rcases m with _ | m
  · refine hd_raw.congr_deriv ?_
    simp
  refine hd_raw.congr_deriv ?_
  have hsplit := integral_interpolating_fixed_center_deriv_split (N := N) (M := M)
    hu q r a hs.1.le m
  have hext := integral_interpolating_external_field_ibp_pow (N := N) (M := M)
    hu.measurable hu.abs_le q hr0 a hs.1.le hs.2 m
  have hfield (j : Fin M) := integral_interpolating_field_deriv_ibp_pow (N := N) (M := M)
    hu hq r a hs m j
  have hcomb := regroup_fixed_center_ibp_terms (N := N) (M := M) hu hq r a hs.1.le m
  dsimp only [P, P_g, P_z, P_z', μ_s, S_fn, E_s, A] at *
  simp only [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega]
  rw [mul_assoc, hsplit, mul_sub, hext, Finset.sum_congr rfl fun j _ => hfield j, hcomb]
  push_cast
  ring

/-- **Talagrand Section 2.5, Eqs. (2.107)--(2.108): centered-moment ODE along `s`.**
Let `A(s', ω) = (N + 1)⁻¹ log ∫ exp(E_s(s', ω, x)) dμ_s` and
`RS(s') = perceptronRSFunctional u (M / (N + 1)) r q + ((1 - s') / 2) * r * (1 - q)`, with
`V(s', ω) = A(s', ω) - RS(s')`. Under `SmartPathPotential₂`, `q ∈ [0, 1]`, and `r ≥ 0` (with no
fixed-point or small-load hypotheses), for every `s ∈ (0, 1)` and `k : ℕ`,
`d/ds 𝔼[V(s)^k] = VII + VIII + IX`, where
- `VII = -(k / 2) 𝔼[⟨(R_{1,2} - q)((N + 1)⁻¹ ∑_j u'(S^1_{j,s}) u'(S^2_{j,s}) - r)⟩_s V(s)^{k-1}]`,
- `VIII = (k(k - 1) / (2(N + 1)))` times
  `𝔼[⟨(R_{1,2} - q)((N + 1)⁻¹ ∑_j u'(S^1_{j,s}) u'(S^2_{j,s}) - r)⟩_s V(s)^{k-2}]`,
- `IX = -(r q / (2(N + 1))) k(k - 1) 𝔼[V(s)^{k-2}]`. -/
theorem hasDerivAt_interpolating_centered_moment_pow
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (k : ℕ) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let S_fn (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (j : Fin M) : ℝ :=
      Real.sqrt s' * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s') * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j)
    let E_s (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ j : Fin M, u (S_fn s' ω x j)) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s') * ω.2 i * Real.sqrt r
    let A (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
      ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s s' ω x) ∂μ_s)
    let RS (s' : ℝ) : ℝ :=
      perceptronRSFunctional u ((M : ℝ) / ((N : ℝ) + 1)) r q + ((1 - s') / 2) * r * (1 - q)
    let V (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
      A s' ω - RS s'
    HasDerivAt (fun s' => ∫ ω, V s' ω ^ k ∂P)
      ((-(k : ℝ) / 2 * ∫ ω,
          (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
            ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
              ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
                deriv u (S_fn s ω (σ 0) j) * deriv u (S_fn s ω (σ 1) j)) - r)
            ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s s ω))) *
          V s ω ^ (k - 1) ∂P) +
        ((k : ℝ) * ((k : ℝ) - 1) / (2 * ((N : ℝ) + 1)) * ∫ ω,
          (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
            ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
              ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
                deriv u (S_fn s ω (σ 0) j) * deriv u (S_fn s ω (σ 1) j)) - r)
            ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s s ω))) *
          V s ω ^ (k - 2) ∂P) +
        (-(r * q / (2 * ((N : ℝ) + 1))) * (k : ℝ) * ((k : ℝ) - 1) *
          ∫ ω, V s ω ^ (k - 2) ∂P)) s := by
  intro P_g P_z P_z' P μ_s S_fn E_s A RS V
  let a0 := RS s
  let φ (m : ℕ) (s' : ℝ) : ℝ := ∫ ω, (A s' ω - a0) ^ m ∂P
  let z (s' : ℝ) : ℝ := a0 - RS s'
  let D_m (m : ℕ) : ℝ :=
    -((m : ℝ) / 2) * ∫ ω,
        (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
          ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
            ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
              deriv u (S_fn s ω (σ 0) j) * deriv u (S_fn s ω (σ 1) j)) - r)
          ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s s ω))) *
        (A s ω - a0) ^ (m - 1) ∂P +
      ((m : ℝ) * ((m : ℝ) - 1) / (2 * ((N : ℝ) + 1))) * ∫ ω,
        (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
          ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
            ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
              deriv u (S_fn s ω (σ 0) j) * deriv u (S_fn s ω (σ 1) j)) - r)
          ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s s ω))) *
        (A s ω - a0) ^ (m - 2) ∂P -
      ((m : ℝ) * r * (1 - q) / 2) * ∫ ω, (A s ω - a0) ^ (m - 1) ∂P -
      (r * q / (2 * ((N : ℝ) + 1)) * (m : ℝ) * ((m : ℝ) - 1)) *
        ∫ ω, (A s ω - a0) ^ (m - 2) ∂P
  have hD (m : ℕ) : HasDerivAt (φ m) (D_m m) s :=
    hasDerivAt_interpolating_fixed_center_pow_regrouped (N := N) (M := M) hu hq hr0 a0 hs m
  have hz' : HasDerivAt z (r * (1 - q) / 2) s := by
    have hRS : HasDerivAt RS (-(r * (1 - q) / 2)) s := by
      have h1 : HasDerivAt (fun s' : ℝ => 1 - s') (-1) s := (hasDerivAt_id s).const_sub 1
      exact ((((h1.div_const 2).mul_const r).mul_const (1 - q)).const_add _).congr_deriv (by ring)
    exact (hRS.const_sub a0).congr_deriv (by ring)
  have hzs : z s = 0 := sub_self _
  have hint {s' : ℝ} (hs'0 : 0 ≤ s') (m : ℕ) : Integrable (fun ω => (A s' ω - a0) ^ m) P :=
    MemLp.integrable_pow (m := m)
      (memLp_interp_log_partition_and_deriv (N := N) (M := M) hu.measurable hu.abs_le (D₁ := D₁)
        q r a0 1 hs'0 ((m : ℕ) : ℝ≥0)).2.2
  have hsum_eq :
      (fun s' => ∫ ω, V s' ω ^ k ∂P) =ᶠ[𝓝 s]
      (fun s' => ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (z s' ^ i * φ (k - i) s')) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
    have e (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
        V s' ω ^ k =
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (z s' ^ i * (A s' ω - a0) ^ (k - i)) := by
      have hV : V s' ω = z s' + (A s' ω - a0) := by dsimp only [V, z]; ring
      rw [hV, add_pow]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ =>
      ((hint hs'.1.le (k - i)).const_mul (z s' ^ i)).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul]
  have hder : HasDerivAt
      (fun s' => ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (z s' ^ i * φ (k - i) s'))
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        (((i : ℝ) * z s ^ (i - 1) * (r * (1 - q) / 2)) * φ (k - i) s + z s ^ i * D_m (k - i))) s :=
    HasDerivAt.fun_sum fun i _ => ((hz'.pow i).mul (hD (k - i))).const_mul _
  refine (hder.congr_of_eventuallyEq hsum_eq).congr_deriv ?_
  simp only [hzs]
  rw [Finset.sum_choose_mul_deriv_pow_zero k (r * (1 - q) / 2) (fun m => φ m s) D_m]
  dsimp only [D_m, φ, a0, V]
  ring

/-! ### Bounds of the two overlap terms, Eq. (2.109) -/

private lemma rpow_inv_two_mul_product_le
    {I_ov I_emp α L_emp L : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hL : 0 < L) (hL_emp : 0 ≤ L_emp) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hI_ov0 : 0 ≤ I_ov) (hI_emp0 : 0 ≤ I_emp)
    (h_ov : I_ov ≤ (64 * (k : ℝ) / L) ^ k)
    (h_emp : I_emp ≤ (α * (k : ℝ) * L_emp / L) ^ k) :
    I_ov ^ (1 / (2 * (k : ℝ))) * I_emp ^ (1 / (2 * (k : ℝ))) ≤
      Real.sqrt (64 * (k : ℝ) * ((k : ℝ) * L_emp)) / L := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h1 : I_ov ^ (1 / (2 * (k : ℝ))) ≤ Real.sqrt (64 * (k : ℝ) / L) := by
    have hb0 : 0 ≤ 64 * (k : ℝ) / L := by positivity
    calc I_ov ^ (1 / (2 * (k : ℝ)))
        ≤ ((64 * (k : ℝ) / L) ^ k) ^ (1 / (2 * (k : ℝ))) :=
          Real.rpow_le_rpow hI_ov0 h_ov (by positivity)
      _ = (64 * (k : ℝ) / L) ^ (1 / (2 : ℝ)) := by
          rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hb0]
          congr 1; field_simp
      _ = Real.sqrt (64 * (k : ℝ) / L) := (Real.sqrt_eq_rpow _).symm
  have h2 : I_emp ^ (1 / (2 * (k : ℝ))) ≤ Real.sqrt ((k : ℝ) * L_emp / L) := by
    have hα_le : α * (k : ℝ) * L_emp / L ≤ (k : ℝ) * L_emp / L := by
      refine div_le_div_of_nonneg_right ?_ hL.le
      calc α * (k : ℝ) * L_emp ≤ 1 * (k : ℝ) * L_emp :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα1 hk_pos.le) hL_emp
        _ = (k : ℝ) * L_emp := by ring
    have hb0 : 0 ≤ (k : ℝ) * L_emp / L := by positivity
    calc I_emp ^ (1 / (2 * (k : ℝ)))
        ≤ (((k : ℝ) * L_emp / L) ^ k) ^ (1 / (2 * (k : ℝ))) :=
          Real.rpow_le_rpow hI_emp0
            (h_emp.trans (pow_le_pow_left₀ (by positivity) hα_le k)) (by positivity)
      _ = ((k : ℝ) * L_emp / L) ^ (1 / (2 : ℝ)) := by
          rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hb0]
          congr 1; field_simp
      _ = Real.sqrt ((k : ℝ) * L_emp / L) := (Real.sqrt_eq_rpow _).symm
  calc I_ov ^ (1 / (2 * (k : ℝ))) * I_emp ^ (1 / (2 * (k : ℝ)))
      ≤ Real.sqrt (64 * (k : ℝ) / L) * Real.sqrt ((k : ℝ) * L_emp / L) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hI_emp0 _) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((64 * (k : ℝ) * ((k : ℝ) * L_emp)) / L ^ 2) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; ring
    _ = Real.sqrt (64 * (k : ℝ) * ((k : ℝ) * L_emp)) / L := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hL.le]

private lemma measurable_and_integrable_interp_pair_pow_moments
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (r s : ℝ) (k : ℕ) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let S_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (j : Fin M) : ℝ :=
      Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j)
    let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ j : Fin M, u (S_fn ω x j)) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    let A_obs (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q
    let B_obs (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
        deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j)) - r
    (Measurable A_obs) ∧
    (∀ ω, Measurable (B_obs ω)) ∧
    (Measurable fun ω =>
      ∫ σ, A_obs σ * B_obs ω σ ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) ∧
    Integrable (fun ω =>
      ∫ σ, A_obs σ ^ (2 * k) ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) P ∧
    Integrable (fun ω =>
      ∫ σ, B_obs ω σ ^ (2 * k) ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) P := by
  intro P_g P_z P_z' P μ_s S_fn E_s A_obs B_obs
  have hEm_joint := measurable_interpEnergy_joint (L := N + 1) (M := M) hu.measurable s q r
  have hAm : Measurable A_obs := by
    refine ((Finset.measurable_sum _ fun i _ => ?_).const_mul _).sub_const q
    exact (measurable_units_cast.comp ((measurable_pi_apply i).comp
        (measurable_fst.comp (measurable_pi_apply 0)))).mul
      (measurable_units_cast.comp ((measurable_pi_apply i).comp
        (measurable_fst.comp (measurable_pi_apply 1))))
  have hBm_joint : Measurable fun p :
      (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
        (Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) => B_obs p.1 p.2 := by
    refine ((Finset.measurable_sum _ fun j _ => ?_).const_mul _).sub_const r
    exact ((measurable_deriv u).comp
      (measurable_interpField_replica_joint (L := N + 1) (M := M) s q j 0)).mul
      ((measurable_deriv u).comp
        (measurable_interpField_replica_joint (L := N + 1) (M := M) s q j 1))
  have hBm_slice (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
      Measurable (B_obs ω) := Measurable.of_uncurry_left hBm_joint
  let G_AB (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
      (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ := A_obs σ * B_obs ω σ
  have hQ_m : Measurable fun ω =>
      ∫ σ, G_AB ω σ ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) :=
    measurable_integral_pi_tilted (μ := μ_s) (E := E_s) (G := G_AB) hEm_joint
      ((hAm.comp measurable_snd).mul hBm_joint)
  let G_A2k (_ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
      (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ := A_obs σ ^ (2 * k)
  have hA2k_int : Integrable (fun ω =>
      ∫ σ, G_A2k ω σ ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) P :=
    integrable_integral_pi_tilted (μ := μ_s) hEm_joint (G := G_A2k)
      ((hAm.comp measurable_snd).pow_const (2 * k)) (M := 2 ^ (2 * k))
      (fun _ σ => by
        dsimp only [G_A2k]; rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_spin_overlap_sub_le_two hq (σ 0).1 (σ 1).1) _)
  let G_B2k (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
      (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ := B_obs ω σ ^ (2 * k)
  let MB : ℝ := ((M : ℝ) / ((N : ℝ) + 1)) * |D₁| ^ 2 + |r|
  have hB2k_int : Integrable (fun ω =>
      ∫ σ, G_B2k ω σ ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) P :=
    integrable_integral_pi_tilted (μ := μ_s) hEm_joint (G := G_B2k)
      (hBm_joint.pow_const (2 * k)) (M := MB ^ (2 * k))
      (fun ω σ => by
        dsimp only [G_B2k]; rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_empVar_obs_le (N := N) hu.abs_deriv_le r (S_fn ω (σ 0)) (S_fn ω (σ 1))) _)
  exact ⟨hAm, hBm_slice, hQ_m, hA2k_int, hB2k_int⟩

/-- The common weighted overlap product in the moment ODE. The weight can be any lower
power of the centered free energy. -/
private theorem abs_integral_interpolating_overlap_product_mul_pow_le (D : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N M : ℕ) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        ∀ {m : ℕ}, m < k →
        let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
        let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P := (P_g.prod P_z).prod P_z'
        let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)
        let S_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
            (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (j : Fin M) : ℝ :=
          Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
            Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j)
        let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
            (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
          (∑ j : Fin M, u (S_fn ω x j)) +
            ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
        let A (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
          ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s ω x) ∂μ_s)
        let RS : ℝ :=
          perceptronRSFunctional u ((M : ℝ) / ((N : ℝ) + 1)) r q + ((1 - s) / 2) * r * (1 - q)
        |∫ ω,
            (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
              ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
                ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
                  deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j)) - r)
              ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) *
            (A ω - RS) ^ m ∂P| ≤
          C / ((N : ℝ) + 1) * (∫ ω, |A ω - RS| ^ k ∂P) ^ ((m : ℝ) / (k : ℝ)) := by
  obtain ⟨K_ov, hKov0, h_ov⟩ := integral_interpolating_overlap_pow_le D
  obtain ⟨K_emp, L_emp, hKemp0, hLemp0, h_emp⟩ := integral_interpolating_empirical_variance_pow_le D
  let K : ℝ := max (max K_ov K_emp) 1
  refine ⟨K, le_max_right _ _, ?_⟩
  intro k
  let C : ℝ := Real.sqrt (64 * (k : ℝ) * ((k : ℝ) * L_emp))
  refine ⟨C, by positivity, ?_⟩
  intro N M s hs u hd hb hα q r hq hr m hm P_g P_z P_z' P μ_s S_fn E_s A RS
  have hk_pos : 1 ≤ k := by omega
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hP_prob : IsProbabilityMeasure P := by dsimp only [P, P_g, P_z, P_z']; infer_instance
  let α : ℝ := (M : ℝ) / ((N : ℝ) + 1)
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hα1 : α ≤ 1 := by
    have h1 : α * 1 ≤ α * K := mul_le_mul_of_nonneg_left (le_max_right _ 1) hα0
    linarith [hα]
  have hα_ov : α * K_ov ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _)) hα0).trans hα
  have hα_emp : α * K_emp ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_left _ _)) hα0).trans hα
  have hq_mem : q ∈ Icc (0 : ℝ) 1 := by rw [hq]; exact integral_tanh_sq_sqrt_mem_Icc r
  have hprob_ω (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
      IsProbabilityMeasure (Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) := by
    have := isProbabilityMeasure_tilted_interpEnergy (L := N + 1) hu.measurable
      (fun x => hu.le x) s q r ω
    infer_instance
  obtain ⟨hAm_obs, hBm_obs, hQ_m, hA2k_P, hB2k_P⟩ :=
    measurable_and_integrable_interp_pair_pow_moments (N := N) (M := M) hu hq_mem r s k
  obtain ⟨hm_log, -⟩ := measurable_and_abs_log_interpPartition_le (N := N) (M := M)
    hu.measurable hu.abs_le q r hs.1
  have hVm : Measurable fun ω => A ω - RS := (hm_log.const_mul _).sub_const RS
  have hVk_int : Integrable (fun ω => |A ω - RS| ^ k) P := by
    simpa only [Real.norm_eq_abs] using MemLp.integrable_norm_pow' (p := k)
      (memLp_interp_log_partition_and_deriv (N := N) (M := M) hu.measurable hu.abs_le (D₁ := D)
        q r RS 1 hs.1 ((k : ℕ) : ℝ≥0)).2.2
  let MA : ℝ := 2
  let MB : ℝ := α * |D| ^ 2 + |r|
  have hQ_bd (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
      |∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
        ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
          ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
            deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j)) - r)
        ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))| ≤ MA * MB :=
    abs_integral_le_of_forall_abs_le _ fun σ =>
      abs_mul_le_mul_of_abs_le (abs_spin_overlap_sub_le_two hq_mem (σ 0).1 (σ 1).1)
        (abs_empVar_obs_le (N := N) hu.abs_deriv_le r (S_fn ω (σ 0)) (S_fn ω (σ 1)))
  have hstep2 := abs_integral_mul_pow_le_rpow_inv_mul_rpow_div hQ_m.aestronglyMeasurable
    hVm.aestronglyMeasurable hm
    (Integrable.of_bound (hQ_m.aestronglyMeasurable.norm.pow k) ((MA * MB) ^ k)
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hQ_bd ω) k)) hVk_int
  have hstep1 := rpow_inv_integral_abs_integral_mul_pow_le (P := P)
    (ν := fun ω => Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))
    (A := fun _ σ => (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q)
    (B := fun ω σ => (((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
      deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j)) - r) hk_pos
    (fun _ => MemLp.of_bound hAm_obs.aestronglyMeasurable _ (ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs]; exact abs_spin_overlap_sub_le_two hq_mem (σ 0).1 (σ 1).1))
    (fun ω => MemLp.of_bound (hBm_obs ω).aestronglyMeasurable _ (ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs]
      exact abs_empVar_obs_le (N := N) hu.abs_deriv_le_abs r (S_fn ω (σ 0)) (S_fn ω (σ 1))))
    hQ_m.aestronglyMeasurable hA2k_P hB2k_P
  have h_ov_k := h_ov N M hs hd hb hα_ov hq hr k
  have h_emp_k := h_emp N M hs hd hb hα_emp hq hr k
  dsimp only at h_ov_k h_emp_k
  have hprod := rpow_inv_two_mul_product_le hk_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)
    hLemp0 hα0 hα1
    (integral_nonneg fun _ => integral_nonneg fun _ => Even.pow_nonneg ⟨k, by ring⟩ _)
    (integral_nonneg fun _ => integral_nonneg fun _ => Even.pow_nonneg ⟨k, by ring⟩ _)
    h_ov_k h_emp_k
  exact hstep2.trans (mul_le_mul_of_nonneg_right (hstep1.trans hprod)
    (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _))

/-- **Talagrand Section 2.5, Eq. (2.109), first inequality (`|VII|` bound):**
Given `D`, choose `K ≥ 1` before the order `k` and the bound constant `C`. Under (2.7),
`α K ≤ 1`, `(q, r)` solving (2.68), and `s ∈ [0, 1]`,
`|VII| ≤ (C / (N + 1)) * (𝔼|V(s)|^k)^{((k - 1 : ℕ) : ℝ) / k}`. -/
theorem abs_interpolating_overlap_product_mul_pow_sub_one_le (D : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N M : ℕ) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
        let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P := (P_g.prod P_z).prod P_z'
        let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)
        let S_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
            (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (j : Fin M) : ℝ :=
          Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
            Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j)
        let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
            (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
          (∑ j : Fin M, u (S_fn ω x j)) +
            ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
        let A (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
          ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s ω x) ∂μ_s)
        let RS : ℝ :=
          perceptronRSFunctional u ((M : ℝ) / ((N : ℝ) + 1)) r q + ((1 - s) / 2) * r * (1 - q)
        |-(k : ℝ) / 2 * ∫ ω,
            (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
              ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
                ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
                  deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j)) - r)
              ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) *
            (A ω - RS) ^ (k - 1) ∂P| ≤
          C / ((N : ℝ) + 1) * (∫ ω, |A ω - RS| ^ k ∂P) ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) := by
  obtain ⟨K, hK, h⟩ := abs_integral_interpolating_overlap_product_mul_pow_le D
  refine ⟨K, hK, ?_⟩
  intro k
  obtain ⟨C, hC, hbound⟩ := h k
  let C' : ℝ := ((k : ℝ) / 2) * C
  refine ⟨C', by dsimp only [C']; positivity, ?_⟩
  intro N M s hs u hd hb hα q r hq hr P_g P_z P_z' P μ_s S_fn E_s A RS
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [C']
  have hbnd := hbound N M hs hd hb hα hq hr (m := k - 1) (by omega)
  dsimp only at hbnd
  rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos zero_lt_two]
  calc ((k : ℝ) / 2) * _ ≤ ((k : ℝ) / 2) *
      (C / ((N : ℝ) + 1) * (∫ ω, |A ω - RS| ^ k ∂P) ^ (((k - 1 : ℕ) : ℝ) / k)) :=
        mul_le_mul_of_nonneg_left hbnd (by positivity)
    _ = _ := by dsimp only [C']; ring

/-- **Talagrand Section 2.5, Eq. (2.109), second inequality (`|VIII|` bound):**
Given `D`, choose `K ≥ 1` before the order `k` and the bound constant `C`. Under (2.7),
`α K ≤ 1`, `(q, r)` solving (2.68), and `s ∈ [0, 1]`,
`|VIII| ≤ (C / (N + 1)²) * (𝔼|V(s)|^k)^{((k - 2 : ℕ) : ℝ) / k}`. -/
theorem abs_interpolating_overlap_product_mul_pow_sub_two_le (D : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N M : ℕ) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
        let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P := (P_g.prod P_z).prod P_z'
        let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)
        let S_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
            (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (j : Fin M) : ℝ :=
          Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
            Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j)
        let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
            (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
          (∑ j : Fin M, u (S_fn ω x j)) +
            ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
        let A (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
          ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s ω x) ∂μ_s)
        let RS : ℝ :=
          perceptronRSFunctional u ((M : ℝ) / ((N : ℝ) + 1)) r q + ((1 - s) / 2) * r * (1 - q)
        |(k : ℝ) * ((k : ℝ) - 1) / (2 * ((N : ℝ) + 1)) * ∫ ω,
            (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
              ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
                ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
                  deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j)) - r)
              ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) *
            (A ω - RS) ^ (k - 2) ∂P| ≤
          C / ((N : ℝ) + 1) ^ 2 * (∫ ω, |A ω - RS| ^ k ∂P) ^ (((k - 2 : ℕ) : ℝ) / (k : ℝ)) := by
  obtain ⟨K, hK, h⟩ := abs_integral_interpolating_overlap_product_mul_pow_le D
  refine ⟨K, hK, ?_⟩
  intro k
  obtain ⟨C, hC, hbound⟩ := h k
  let C' : ℝ := ((k : ℝ) * ((k - 1 : ℕ) : ℝ) / 2) * C
  refine ⟨C', by dsimp only [C']; positivity, ?_⟩
  intro N M s hs u hd hb hα q r hq hr P_g P_z P_z' P μ_s S_fn E_s A RS
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have hcoeff : (k : ℝ) * ((k : ℝ) - 1) = 0 := by interval_cases k <;> norm_num
    rw [hcoeff, zero_div, zero_mul, abs_zero]
    dsimp only [C']
    positivity
  have hsub1 : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hbnd := hbound N M hs hd hb hα hq hr (m := k - 2) (by omega)
  dsimp only at hbnd
  rw [hsub1, abs_mul, abs_div,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg (k - 1))),
    abs_of_pos (by positivity : (0 : ℝ) < 2 * ((N : ℝ) + 1))]
  calc ((k : ℝ) * ((k - 1 : ℕ) : ℝ) / (2 * ((N : ℝ) + 1))) * _
      ≤ ((k : ℝ) * ((k - 1 : ℕ) : ℝ) / (2 * ((N : ℝ) + 1))) *
        (C / ((N : ℝ) + 1) * (∫ ω, |A ω - RS| ^ k ∂P) ^ (((k - 2 : ℕ) : ℝ) / k)) :=
          mul_le_mul_of_nonneg_left hbnd (by positivity)
    _ = _ := by dsimp only [C']; field_simp

end SpinGlasses
