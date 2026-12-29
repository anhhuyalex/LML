/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiEvalPair
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothing
import LeanMachineLearning.ForMathlib.Probability.Gibbs.GaussianRowIntegrationByParts

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OneRowEstimates
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ConstraintPotential
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ExponentialNormMoment
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RowSplitting
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The field of one constraint after Gaussian integration by parts

## Main declarations

* `SpinGlasses.exists_integral_abs_overlap_sub_mean_le`
* `SpinGlasses.abs_integral_replicas_overlap_mul_sub_le`
* `SpinGlasses.integral_integral_field_mul_prod_eq`: integration by parts in one constraint, for a
  product of bounded functions of the fields of the replicas.
* `SpinGlasses.exists_abs_integral_field_mul_deriv_sub_le`: the means of the field of one
  constraint times `u'`, up to `K / √N`.
-/

public section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace Real SpinGlasses.DisorderNotation

namespace SpinGlasses

open scoped ConstraintOverlaps

/-- **Overlap concentration in mean.** The mean distances of the overlaps from their means `ρ` and
`q` are of order `1 / √N`, uniformly in the potentials, and `0 ≤ q ≤ ρ ≤ Q`. -/
theorem exists_integral_abs_overlap_sub_mean_le (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ (K Q : ℝ) (N₀ : ℕ), 0 ≤ K ∧ 0 ≤ Q ∧ 0 < N₀ ∧
      ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ),
      N₀ ≤ N → κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * N → (∀ j, IsConstraintPotential D (u j)) →
      ∀ ρ q : ℝ, ρ = selfOverlap[N, M, κ, h, u] → q = overlap[N, M, κ, h, u] →
      0 ≤ q ∧ q ≤ ρ ∧ ρ ≤ Q ∧ ∃ V : Dis[N, M] → ℝ, Integrable V law[N, M] ∧
        ∫ d, V d ∂law[N, M] ≤ K / Real.sqrt N ∧ ∀ d : Dis[N, M],
          (∫ σ : ℝ^N, |(N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ| ∂gibbs[κ, h, u, d]) +
            ∫ p : ℝ^N × ℝ^N, |(N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q|
              ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d]) ≤ V d := by
  obtain ⟨K, Q, N₀, hK, hQ, hN₀, hW⟩ :=
    IsConstraintPotential.exists_weighted_overlap_error_le κ₀ h₀ D hκ₀ le_rfl
  refine ⟨K, Q, N₀, hK, hQ, hN₀, fun N M κ h u hN hκ hh hM hu ρ q hρ hq => ?_⟩
  obtain ⟨hq0, hqρ, hρQ, -, hW'⟩ := hW N M κ h u hN hκ hh hM hu ρ q hρ hq
  obtain ⟨V, hVi, hVle, hVd⟩ := hW' ρ q
  refine ⟨hq0, hqρ, hρQ, V, hVi, ?_, fun d => ?_⟩
  · simpa only [sub_self, abs_zero, add_zero, div_eq_mul_inv] using hVle
  · have := isProbabilityMeasure_shcherbinaTirozziGibbs (h := h) (hκ₀.trans_le hκ)
      (fun j => (hu j).measurable) (fun j => (hu j).nonpos) d.1 d.2
    simpa only [zero_mul, Real.exp_zero, integral_const, probReal_univ, one_smul, mul_one]
      using hVd d

/-- An overlap multiplied by a bounded function of the replicas can be replaced by a number, at
fixed disorder. -/
private theorem abs_integral_pi_overlap_mul_sub_le {N : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    {C ρ q : ℝ} {G : Measure (ℝ^N)} [IsProbabilityMeasure G]
    (h₁ : Integrable (fun σ : ℝ^N => (N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ) G)
    (h₂ : Integrable (fun p : ℝ^N × ℝ^N => (N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q) (G.prod G)) (a b : J)
    {χ : (J → ℝ^N) → ℝ} (hχ : Measurable χ) (hC : ∀ σ, |χ σ| ≤ C) :
    |(∫ σ : J → ℝ^N, (N : ℝ)⁻¹ * ⟪σ a, σ b⟫ * χ σ ∂(Measure.pi fun _ : J => G)) -
        (if a = b then ρ else q) * ∫ σ : J → ℝ^N, χ σ ∂(Measure.pi fun _ : J => G)| ≤
      C * ((∫ σ : ℝ^N, |(N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ| ∂G) +
        ∫ p : ℝ^N × ℝ^N, |(N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q| ∂(G.prod G)) := by
  set c := if a = b then ρ else q with hc
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have h1 := integrable_and_integral_pi_pair h₁.abs h₂.abs a b
  have e (σ : J → ℝ^N) : (if a = b then |(N : ℝ)⁻¹ * ‖σ a‖ ^ 2 - ρ| else
      |(N : ℝ)⁻¹ * ⟪σ a, σ b⟫ - q|) = |(N : ℝ)⁻¹ * ⟪σ a, σ b⟫ - c| := by
    rw [hc]
    split
    · next hab => rw [hab, real_inner_self_eq_norm_sq]
    · rfl
  simp only [e] at h1
  have hχi : Integrable χ (Measure.pi fun _ : J => G) :=
    Integrable.of_bound hχ.aestronglyMeasurable C (ae_of_all _ hC)
  have hle (σ : J → ℝ^N) : ‖((N : ℝ)⁻¹ * ⟪σ a, σ b⟫ - c) * χ σ‖ ≤
      C * |(N : ℝ)⁻¹ * ⟪σ a, σ b⟫ - c| := by
    rw [norm_mul, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC σ) (abs_nonneg _)
  have hdi := (h1.1.const_mul C).mono' (f := fun σ : J → ℝ^N =>
    ((N : ℝ)⁻¹ * ⟪σ a, σ b⟫ - c) * χ σ) (by fun_prop) (ae_of_all _ hle)
  have e2 : (∫ σ : J → ℝ^N, (N : ℝ)⁻¹ * ⟪σ a, σ b⟫ * χ σ ∂(Measure.pi fun _ : J => G)) =
      (∫ σ : J → ℝ^N, ((N : ℝ)⁻¹ * ⟪σ a, σ b⟫ - c) * χ σ ∂(Measure.pi fun _ : J => G)) +
        c * ∫ σ : J → ℝ^N, χ σ ∂(Measure.pi fun _ : J => G) := by
    rw [← integral_const_mul, ← integral_add hdi (hχi.const_mul c)]
    exact integral_congr_ae (ae_of_all _ fun σ => by ring)
  rw [e2, add_sub_cancel_right, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h1.1.const_mul C) (ae_of_all _ hle)).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left (h1.2.trans_le ?_) hC0
  split
  · exact le_add_of_nonneg_right (integral_nonneg fun _ => abs_nonneg _)
  · exact le_add_of_nonneg_left (integral_nonneg fun _ => abs_nonneg _)

/-- An overlap multiplied by a bounded function of the disorder and the replicas can be replaced by
its mean. -/
theorem abs_integral_replicas_overlap_mul_sub_le {N M : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    {κ h C ρ q : ℝ} (hκ : 0 < κ) {u : Fin M → ℝ → ℝ} (hu : ∀ j, Measurable (u j))
    (hu0 : ∀ j x, u j x ≤ 0) {V : Dis[N, M] → ℝ} (hV : Integrable V law[N, M])
    (hVd : ∀ d : Dis[N, M], (∫ σ : ℝ^N, |(N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ| ∂gibbs[κ, h, u, d]) +
      ∫ p : ℝ^N × ℝ^N, |(N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q|
        ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d]) ≤ V d) (a b : J)
    {χ : Dis[N, M] → (J → ℝ^N) → ℝ} (hχ : Measurable fun p : Dis[N, M] × (J → ℝ^N) => χ p.1 p.2)
    (hC : ∀ d σ, |χ d σ| ≤ C) :
    Integrable (fun d : Dis[N, M] => ∫ σ : J → ℝ^N, (N : ℝ)⁻¹ * ⟪σ a, σ b⟫ * χ d σ
        ∂(Measure.pi fun _ : J => gibbs[κ, h, u, d])) law[N, M] ∧
      |(∫ d : Dis[N, M], ∫ σ : J → ℝ^N, (N : ℝ)⁻¹ * ⟪σ a, σ b⟫ * χ d σ
          ∂(Measure.pi fun _ : J => gibbs[κ, h, u, d]) ∂law[N, M]) -
        (if a = b then ρ else q) * ∫ d : Dis[N, M], ∫ σ : J → ℝ^N, χ d σ
          ∂(Measure.pi fun _ : J => gibbs[κ, h, u, d]) ∂law[N, M]| ≤ C * ∫ d, V d ∂law[N, M] := by
  set c := if a = b then ρ else q with hc
  have hprob (d : Dis[N, M]) : IsProbabilityMeasure gibbs[κ, h, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziGibbs hκ hu hu0 d.1 d.2
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have hE := (measurable_shcherbinaTirozziHamiltonian (N := N) κ h hu).neg
  have hm₁ : Measurable fun d : Dis[N, M] => ∫ σ : J → ℝ^N, (N : ℝ)⁻¹ * ⟪σ a, σ b⟫ * χ d σ
      ∂(Measure.pi fun _ : J => gibbs[κ, h, u, d]) :=
    measurable_integral_pi_tilted
      (E := fun (d : Dis[N, M]) σ => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ) hE
      (G := fun d (σ : J → ℝ^N) => (N : ℝ)⁻¹ * ⟪σ a, σ b⟫ * χ d σ)
      ((by fun_prop : Measurable fun p : Dis[N, M] × (J → ℝ^N) =>
        (N : ℝ)⁻¹ * ⟪p.2 a, p.2 b⟫).mul hχ)
  have hm₂ : Measurable fun d : Dis[N, M] => ∫ σ : J → ℝ^N, χ d σ
      ∂(Measure.pi fun _ : J => gibbs[κ, h, u, d]) :=
    measurable_integral_pi_tilted
      (E := fun (d : Dis[N, M]) σ => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ) hE (G := χ) hχ
  have hi₂ : Integrable (fun d : Dis[N, M] => ∫ σ : J → ℝ^N, χ d σ
      ∂(Measure.pi fun _ : J => gibbs[κ, h, u, d])) law[N, M] :=
    Integrable.of_bound hm₂.aestronglyMeasurable C (ae_of_all _ fun d =>
      (norm_integral_le_of_ae_norm_le (C := C) (ae_of_all _ fun σ => hC _ _)))
  have hpt (d : Dis[N, M]) : |(∫ σ : J → ℝ^N, (N : ℝ)⁻¹ * ⟪σ a, σ b⟫ * χ d σ
      ∂(Measure.pi fun _ : J => gibbs[κ, h, u, d])) - c * ∫ σ : J → ℝ^N, χ d σ
        ∂(Measure.pi fun _ : J => gibbs[κ, h, u, d])| ≤ C * V d := by
    obtain ⟨m1, m2⟩ := memLp_shcherbinaTirozzi_overlaps_sub (h := h) hκ hu hu0 d ρ q 2
    exact (abs_integral_pi_overlap_mul_sub_le (m1.integrable one_le_two) (m2.integrable one_le_two)
      a b hχ.of_uncurry_left (hC d)).trans (mul_le_mul_of_nonneg_left (hVd d) hC0)
  have hi₃ := (hV.const_mul C).mono' (hm₁.sub (hm₂.const_mul c)).aestronglyMeasurable
    (ae_of_all _ fun d => (Real.norm_eq_abs _).trans_le (hpt d))
  have hi₁ := (hi₃.add (hi₂.const_mul c)).congr (ae_of_all _ fun d => sub_add_cancel _ _)
  refine ⟨hi₁, ?_⟩
  rw [← integral_const_mul, ← integral_sub hi₁ (hi₂.const_mul c), ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (hV.const_mul C) (ae_of_all _ fun d =>
    (Real.norm_eq_abs _).trans_le (hpt d))).trans_eq (integral_const_mul _ _)

/-- The field of a constraint multiplied by a bounded function of the disorder and the replicas is
integrable. -/
theorem integrable_integral_replicas_field_mul {N M : ℕ} {J : Type*} [Fintype J]
    {κ h C ρ q : ℝ} (hκ : 0 < κ) {u : Fin M → ℝ → ℝ} (hu : ∀ j, Measurable (u j))
    (hu0 : ∀ j x, u j x ≤ 0) {V : Dis[N, M] → ℝ} (hV : Integrable V law[N, M])
    (hVd : ∀ d : Dis[N, M], (∫ σ : ℝ^N, |(N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ| ∂gibbs[κ, h, u, d]) +
      ∫ p : ℝ^N × ℝ^N, |(N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q|
        ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d]) ≤ V d) (k : Fin M) (a : J)
    {χ : Dis[N, M] → (J → ℝ^N) → ℝ} (hχ : Measurable fun p : Dis[N, M] × (J → ℝ^N) => χ p.1 p.2)
    (hC : ∀ d σ, |χ d σ| ≤ C) :
    Integrable (fun d : Dis[N, M] => ∫ σ : J → ℝ^N,
      ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ a i) * χ d σ
        ∂(Measure.pi fun _ : J => gibbs[κ, h, u, d])) law[N, M] := by
  classical
  have hprob (d : Dis[N, M]) : IsProbabilityMeasure gibbs[κ, h, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziGibbs hκ hu hu0 d.1 d.2
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have hm : Measurable fun d : Dis[N, M] => ∫ σ : J → ℝ^N,
      ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ a i) * χ d σ
        ∂(Measure.pi fun _ : J => gibbs[κ, h, u, d]) :=
    measurable_integral_pi_tilted
      (E := fun (d : Dis[N, M]) σ => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)
      (measurable_shcherbinaTirozziHamiltonian (N := N) κ h hu).neg
      (G := fun d (σ : J → ℝ^N) => ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ a i) * χ d σ)
      ((by fun_prop : Measurable fun p : Dis[N, M] × (J → ℝ^N) =>
        (Real.sqrt N)⁻¹ * ∑ i, p.1.1 k i * p.2 a i).mul hχ)
  have h1 := (abs_integral_replicas_overlap_mul_sub_le hκ hu hu0 hV hVd a a
    (χ := fun _ (_ : J → ℝ^N) => 1) measurable_const (C := 1) (fun _ _ => by simp)).1
  simp only [mul_one] at h1
  have h2 : Integrable (fun d : Dis[N, M] => ∑ i, d.1 k i ^ 2) law[N, M] := by
    refine Integrable.comp_fst (f := fun g : Fin M → Fin N → ℝ => ∑ i, g k i ^ 2) ?_ _
    refine integrable_finsetSum _ fun i _ => ?_
    refine integrable_comp_eval (μ := fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
      (i := k) (f := fun g : Fin N → ℝ => g i ^ 2) ?_
    exact integrable_comp_eval (μ := fun _ : Fin N => gaussianReal 0 1) (i := i)
      (f := fun x : ℝ => x ^ 2) (memLp_id_gaussianReal 2).integrable_sq
  refine ((h2.add h1).const_mul C).mono' hm.aestronglyMeasurable (ae_of_all _ fun d => ?_)
  have hR : Integrable (fun σ : J → ℝ^N => (N : ℝ)⁻¹ * ⟪σ a, σ a⟫)
      (Measure.pi fun _ : J => gibbs[κ, h, u, d]) := by
    obtain ⟨m1, -⟩ := memLp_shcherbinaTirozzi_overlaps_sub (h := h) hκ hu hu0 d 0 0 2
    have m2 := (measurePreserving_eval (fun _ : J => gibbs[κ, h, u, d]) a
      ).integrable_comp_of_integrable (m1.integrable one_le_two)
    refine m2.congr (ae_of_all _ fun σ => ?_)
    simp only [Function.comp_apply, Function.eval, sub_zero, real_inner_self_eq_norm_sq]
  refine (norm_integral_le_of_norm_le (((integrable_const (∑ i, d.1 k i ^ 2)).add hR).const_mul C)
    (ae_of_all _ fun σ => ?_)).trans_eq ?_
  · rw [norm_mul, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul (hC d σ) ?_ (abs_nonneg _) hC0
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (d.1 k) (σ a)
    rw [← EuclideanSpace.real_norm_sq_eq, ← real_inner_self_eq_norm_sq] at hcs
    have hs : (Real.sqrt N)⁻¹ ^ 2 = (N : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    have hg : 0 ≤ ∑ i, d.1 k i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hr : 0 ≤ (N : ℝ)⁻¹ * ⟪σ a, σ a⟫ :=
      mul_nonneg (by positivity) real_inner_self_nonneg
    refine abs_le_of_sq_le_sq ?_ (add_nonneg hg hr)
    rw [mul_pow, hs]
    refine (mul_le_mul_of_nonneg_left hcs (by positivity)).trans ?_
    simp only [Pi.add_apply]
    nlinarith only [hg, hr, mul_nonneg hg hr]
  · rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hR, integral_const, probReal_univ, one_smul]

/-- An identity for one additional row at each fixed disorder of the system without the constraint
`k` gives the identity for the averages of the full system. -/
private theorem integral_field_mul_eq_of_row_identity {N M : ℕ} {R : Type*} [Fintype R]
    {κ h ρ q : ℝ} (hκ : 0 < κ) {u : Fin (M + 1) → ℝ → ℝ}
    (hu : ∀ j, Measurable (u j)) (hu0 : ∀ j x, u j x ≤ 0) {V : Dis[N, M + 1] → ℝ}
    (hV : Integrable V law[N, M + 1])
    (hVd : ∀ d : Dis[N, M + 1], (∫ σ : ℝ^N, |(N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ| ∂gibbs[κ, h, u, d]) +
      ∫ p : ℝ^N × ℝ^N, |(N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q|
        ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d]) ≤ V d) (k : Fin (M + 1)) (i₀ : R)
    {F₀ : (Fin N → ℝ) → (R → ℝ^N) → ℝ} {F₁ : R → (Fin N → ℝ) → (R → ℝ^N) → ℝ}
    {F₂ : (Fin N → ℝ) → (Option R → ℝ^N) → ℝ} {C₀ C₂ : ℝ} {C₁ : R → ℝ}
    (hF₀ : Measurable fun p : (Fin N → ℝ) × (R → ℝ^N) => F₀ p.1 p.2)
    (hF₁ : ∀ j, Measurable fun p : (Fin N → ℝ) × (R → ℝ^N) => F₁ j p.1 p.2)
    (hF₂ : Measurable fun p : (Fin N → ℝ) × (Option R → ℝ^N) => F₂ p.1 p.2)
    (hb₀ : ∀ g σ, |F₀ g σ| ≤ C₀) (hb₁ : ∀ j g σ, |F₁ j g σ| ≤ C₁ j) (hb₂ : ∀ g σ, |F₂ g σ| ≤ C₂)
    {ν : Dis[N, M] → (Fin N → ℝ) → Measure (ℝ^N)}
    (hν : ∀ d g, ν d g = Measure.tilted volume fun x =>
      -shcherbinaTirozziHamiltonian κ h (fun j => u (k.succAbove j)) d.1 d.2 x +
        u k ((Real.sqrt N)⁻¹ * ∑ i, g i * x i))
    (hrow : ∀ d : Dis[N, M], ∫ g, ∫ σ, ((Real.sqrt N)⁻¹ * ∑ i, g i * σ i₀ i) * F₀ g σ
          ∂(Measure.pi fun _ : R => ν d g) ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) =
        (∑ j, ∫ g, ∫ σ : R → ℝ^N, (N : ℝ)⁻¹ * ⟪σ i₀, σ j⟫ * F₁ j g σ
          ∂(Measure.pi fun _ : R => ν d g) ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)) -
        Fintype.card R * ∫ g, ∫ σ : Option R → ℝ^N, (N : ℝ)⁻¹ * ⟪σ (some i₀), σ none⟫ * F₂ g σ
          ∂(Measure.pi fun _ : Option R => ν d g)
          ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)) :
    ∫ d : Dis[N, M + 1], ∫ σ : R → ℝ^N,
        ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i₀ i) * F₀ (d.1 k) σ
        ∂(Measure.pi fun _ : R => gibbs[κ, h, u, d]) ∂law[N, M + 1] =
      (∑ j, ∫ d : Dis[N, M + 1], ∫ σ : R → ℝ^N, (N : ℝ)⁻¹ * ⟪σ i₀, σ j⟫ * F₁ j (d.1 k) σ
          ∂(Measure.pi fun _ : R => gibbs[κ, h, u, d]) ∂law[N, M + 1]) -
        Fintype.card R * ∫ d : Dis[N, M + 1], ∫ σ : Option R → ℝ^N,
          (N : ℝ)⁻¹ * ⟪σ (some i₀), σ none⟫ * F₂ (d.1 k) σ
          ∂(Measure.pi fun _ : Option R => gibbs[κ, h, u, d]) ∂law[N, M + 1] := by
  classical
  obtain rfl : ν = fun d g => _ := funext fun d => funext fun g => hν d g
  have hB₁ (j : R) := (abs_integral_replicas_overlap_mul_sub_le hκ hu hu0 hV hVd i₀ j
    (χ := fun d => F₁ j (d.1 k)) (Measurable.comp
      (g := fun p : (Fin N → ℝ) × (R → ℝ^N) => F₁ j p.1 p.2)
      (f := fun p : Dis[N, M + 1] × (R → ℝ^N) => (p.1.1 k, p.2)) (hF₁ j)
        (((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)).prodMk
          measurable_snd)) fun d => hb₁ j _).1
  have hB₂ := (abs_integral_replicas_overlap_mul_sub_le hκ hu hu0 hV hVd (some i₀) none
    (χ := fun d => F₂ (d.1 k)) (Measurable.comp
      (g := fun p : (Fin N → ℝ) × (Option R → ℝ^N) => F₂ p.1 p.2)
      (f := fun p : Dis[N, M + 1] × (Option R → ℝ^N) => (p.1.1 k, p.2)) hF₂
        (((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)).prodMk
          measurable_snd)) fun d => hb₂ _).1
  have hB₀ := integrable_integral_replicas_field_mul hκ hu hu0 hV hVd k i₀
    (χ := fun d => F₀ (d.1 k)) (Measurable.comp
      (g := fun p : (Fin N → ℝ) × (R → ℝ^N) => F₀ p.1 p.2)
      (f := fun p : Dis[N, M + 1] × (R → ℝ^N) => (p.1.1 k, p.2)) hF₀
        (((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)).prodMk
          measurable_snd)) fun d => hb₀ _
  obtain ⟨-, e₀⟩ := integral_integral_pi_shcherbinaTirozziGibbs_eq_removeRow hu k
    (F := fun g (σ : R → ℝ^N) => ((Real.sqrt N)⁻¹ * ∑ i, g i * σ i₀ i) * F₀ g σ)
    ((by fun_prop : Measurable fun p : (Fin N → ℝ) × (R → ℝ^N) =>
      (Real.sqrt N)⁻¹ * ∑ i, p.1 i * p.2 i₀ i).mul hF₀) hB₀
  have e₁ (j : R) := integral_integral_pi_shcherbinaTirozziGibbs_eq_removeRow hu k
    (F := fun g (σ : R → ℝ^N) => (N : ℝ)⁻¹ * ⟪σ i₀, σ j⟫ * F₁ j g σ)
    ((by fun_prop : Measurable fun p : (Fin N → ℝ) × (R → ℝ^N) =>
      (N : ℝ)⁻¹ * ⟪p.2 i₀, p.2 j⟫).mul (hF₁ j)) (hB₁ j)
  have e₂ := integral_integral_pi_shcherbinaTirozziGibbs_eq_removeRow hu k
    (F := fun g (σ : Option R → ℝ^N) => (N : ℝ)⁻¹ * ⟪σ (some i₀), σ none⟫ * F₂ g σ)
    ((by fun_prop : Measurable fun p : (Fin N → ℝ) × (Option R → ℝ^N) =>
      (N : ℝ)⁻¹ * ⟪p.2 (some i₀), p.2 none⟫).mul hF₂) hB₂
  refine e₀.trans (Eq.symm ?_)
  refine (congrArg₂ (fun x y : ℝ => x - Fintype.card R * y)
    (Finset.sum_congr rfl fun j _ => (e₁ j).2) e₂.2).trans ?_
  rw [← integral_const_mul, ← integral_finsetSum _ fun j _ => (e₁ j).1,
    ← integral_sub (integrable_finsetSum _ fun j _ => (e₁ j).1) (e₂.1.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  exact (hrow d).symm

/-- **Gaussian integration by parts in the constraint `k`.** Averaged over the disorder, the field
`S (σ i₀)` of the constraint `k` times bounded functions of the fields of the replicas is expressed
with the overlaps `N⁻¹ ⟪σ i₀, σ j⟫` and with one additional replica. -/
theorem integral_integral_field_mul_prod_eq {N M : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {κ h D ρ q : ℝ} (hκ : 0 < κ) {u : Fin (M + 1) → ℝ → ℝ}
    (hu : ∀ j, IsConstraintPotential D (u j)) {V : Dis[N, M + 1] → ℝ}
    (hV : Integrable V law[N, M + 1])
    (hVd : ∀ d : Dis[N, M + 1], (∫ σ : ℝ^N, |(N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ| ∂gibbs[κ, h, u, d]) +
      ∫ p : ℝ^N × ℝ^N, |(N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q|
        ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d]) ≤ V d) (k : Fin (M + 1)) {ψ : R → ℝ → ℝ}
    (hψ : ∀ r, Differentiable ℝ (ψ r)) {M₀ M₁ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀)
    (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁) (i₀ : R) {S : Dis[N, M + 1] → ℝ^N → ℝ}
    (hS : ∀ d x, S d x = (Real.sqrt N)⁻¹ * ∑ i, d.1 k i * x i) :
    ∫ d : Dis[N, M + 1], ∫ σ : R → ℝ^N, S d (σ i₀) * ∏ r, ψ r (S d (σ r))
        ∂(Measure.pi fun _ : R => gibbs[κ, h, u, d]) ∂law[N, M + 1] =
      (∑ j, ∫ d : Dis[N, M + 1], ∫ σ : R → ℝ^N, (N : ℝ)⁻¹ * ⟪σ i₀, σ j⟫ *
          ((deriv (ψ j) (S d (σ j)) + ψ j (S d (σ j)) * deriv (u k) (S d (σ j))) *
            ∏ r ∈ Finset.univ.erase j, ψ r (S d (σ r)))
          ∂(Measure.pi fun _ : R => gibbs[κ, h, u, d]) ∂law[N, M + 1]) -
        Fintype.card R * ∫ d : Dis[N, M + 1], ∫ σ : Option R → ℝ^N,
          (N : ℝ)⁻¹ * ⟪σ (some i₀), σ none⟫ *
            ((∏ r, ψ r (S d (σ (some r)))) * deriv (u k) (S d (σ none)))
          ∂(Measure.pi fun _ : Option R => gibbs[κ, h, u, d]) ∂law[N, M + 1] := by
  obtain rfl : S = fun d x => (Real.sqrt N)⁻¹ * ∑ i, d.1 k i * x i :=
    funext fun d => funext fun x => hS d x
  have hum (j : Fin (M + 1)) := (hu j).measurable
  have hu0 (j : Fin (M + 1)) := (hu j).nonpos
  have hψm (r : R) := (hψ r).continuous.measurable
  have hψ'm (r : R) := measurable_deriv (ψ r)
  have hu'm := measurable_deriv (u k)
  have hM₀0 : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ i₀ 0)
  let s : ℝ := (Real.sqrt N)⁻¹
  let F₀ (g : Fin N → ℝ) (σ : R → ℝ^N) : ℝ := ∏ r, ψ r (s * ∑ i, g i * σ r i)
  let F₁ (j : R) (g : Fin N → ℝ) (σ : R → ℝ^N) : ℝ :=
    (deriv (ψ j) (s * ∑ i, g i * σ j i) + ψ j (s * ∑ i, g i * σ j i) *
      deriv (u k) (s * ∑ i, g i * σ j i)) *
        ∏ r ∈ Finset.univ.erase j, ψ r (s * ∑ i, g i * σ r i)
  let F₂ (g : Fin N → ℝ) (σ : Option R → ℝ^N) : ℝ :=
    (∏ r, ψ r (s * ∑ i, g i * σ (some r) i)) * deriv (u k) (s * ∑ i, g i * σ none i)
  have hF₀ : Measurable fun p : (Fin N → ℝ) × (R → ℝ^N) => F₀ p.1 p.2 :=
    Finset.measurable_prod _ fun r _ => (hψm r).comp (by fun_prop)
  have hF₁ (j : R) : Measurable fun p : (Fin N → ℝ) × (R → ℝ^N) => F₁ j p.1 p.2 :=
    (((hψ'm j).comp (by fun_prop)).add (((hψm j).comp (by fun_prop)).mul
      (hu'm.comp (by fun_prop)))).mul
        (Finset.measurable_prod _ fun r _ => (hψm r).comp (by fun_prop))
  have hF₂ : Measurable fun p : (Fin N → ℝ) × (Option R → ℝ^N) => F₂ p.1 p.2 :=
    (Finset.measurable_prod _ fun r _ => (hψm r).comp (by fun_prop)).mul (hu'm.comp (by fun_prop))
  have hb (T : Finset R) (x : R → ℝ) : |∏ r ∈ T, ψ r (x r)| ≤ ∏ _r ∈ T, M₀ := by
    rw [Finset.abs_prod]
    gcongr with r
    exact hM₀ r _
  have hD := (hu k).abs_deriv_le
  have hb₁ (j : R) (g : Fin N → ℝ) (σ : R → ℝ^N) :
      |F₁ j g σ| ≤ (M₁ + M₀ * D) * ∏ _r ∈ Finset.univ.erase j, M₀ := by
    rw [abs_mul]
    refine mul_le_mul ((abs_add_le _ _).trans (add_le_add (hM₁ j _) ?_)) (hb _ _) (abs_nonneg _)
      (add_nonneg ((abs_nonneg _).trans (hM₁ j 0)) (mul_nonneg hM₀0 (hu k).bound_nonneg))
    rw [abs_mul]
    exact mul_le_mul (hM₀ j _) (hD _) (abs_nonneg _) hM₀0
  have hb₂ (g : Fin N → ℝ) (σ : Option R → ℝ^N) : |F₂ g σ| ≤ (∏ _r : R, M₀) * D := by
    rw [abs_mul]
    exact mul_le_mul (hb _ _) (hD _) (abs_nonneg _) (by positivity)
  have hs : s ^ 2 = (N : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  refine integral_field_mul_eq_of_row_identity hκ hum hu0 hV hVd k i₀ hF₀ hF₁ hF₂
    (fun g σ => hb Finset.univ _) hb₁ hb₂ (fun _ _ => rfl) fun d => ?_
  obtain ⟨B, -, -, hconf, -⟩ := exists_confinement_shcherbinaTirozziHamiltonian κ h
    (u := fun j => u (k.succAbove j)) (fun j => (hu _).differentiable.continuous) (fun j => hu0 _) d
  have h1 := integral_integral_pi_tilted_row_field_mul_eq hκ (E₀ := fun σ =>
      -shcherbinaTirozziHamiltonian κ h (fun j => u (k.succAbove j)) d.1 d.2 σ)
    (measurable_shcherbinaTirozziHamiltonian_apply κ h (fun j => hum _) d.1 d.2).neg
    hconf s (hu k).differentiable (hu0 k) hD hψ hM₀ hM₁ i₀ fun _ => rfl
  rw [hs] at h1
  exact h1

/-- **Decoupling with an overlap.** An overlap of two replicas times a product of functions of the
fields of the constraint `k` has the mean overlap times the one-dimensional average as its mean, up
to `K / √N`. -/
theorem exists_abs_integral_replicas_overlap_mul_row_sub_le (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀)
    (R : Type*) [Fintype R] [DecidableEq R] (M₀ M₁ M₂ : ℝ) :
    ∃ (K : ℝ) (N₀ : ℕ), 0 ≤ K ∧ 0 < N₀ ∧
      ∀ (N M : ℕ) (κ h : ℝ) (u : Fin (M + 1) → ℝ → ℝ) (k : Fin (M + 1)),
      N₀ ≤ N → κ₀ ≤ κ → |h| ≤ h₀ → M + 1 ≤ 10 * N → (∀ j, IsConstraintPotential D (u j)) →
      ∀ ψ : R → ℝ → ℝ, (∀ r, Differentiable ℝ (ψ r)) → (∀ r, Differentiable ℝ (deriv (ψ r))) →
      (∀ r x, |ψ r x| ≤ M₀) → (∀ r x, |deriv (ψ r) x| ≤ M₁) →
      (∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂) → ∀ a b : R,
      ∀ ρ q : ℝ, ρ = selfOverlap[N, M + 1, κ, h, u] → q = overlap[N, M + 1, κ, h, u] →
      |(∫ d : Dis[N, M + 1], ∫ σ : R → ℝ^N, (N : ℝ)⁻¹ * ⟪σ a, σ b⟫ *
            ∏ r, ψ r ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ r i)
          ∂(Measure.pi fun _ : R => gibbs[κ, h, u, d]) ∂law[N, M + 1]) -
        (if a = b then ρ else q) *
          ∫ z, ∏ r, (∫ ξ, ψ r (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ) *
              Real.exp (u k (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)) /
            ∫ ξ, Real.exp (u k (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)
            ∂(gaussianReal 0 1)| ≤ K / Real.sqrt N := by
  obtain ⟨K₁, Q, N₁, hK₁, hQ, hN₁, h1⟩ := exists_integral_abs_overlap_sub_mean_le κ₀ h₀ D hκ₀
  obtain ⟨K₂, N₂, hK₂, hN₂, h2⟩ := exists_abs_integral_replicas_row_sub_le κ₀ h₀ D hκ₀ R M₀ M₁ M₂
  refine ⟨|∏ _r : R, M₀| * K₁ + Q * K₂, max N₁ N₂, by positivity, hN₁.trans_le (le_max_left _ _),
    fun N M κ h u k hN hκ hh hM hu ψ hψ hψ' hM₀ hM₁ hM₂ a b ρ q hρ hq => ?_⟩
  obtain ⟨hNa, hNb⟩ : N₁ ≤ N ∧ N₂ ≤ N := by simpa only [max_le_iff] using hN
  obtain ⟨hq0, hqρ, hρQ, V, hVi, hVle, hVd⟩ := h1 N (M + 1) κ h u hNa hκ hh hM hu ρ q hρ hq
  have h3 := h2 N M κ h u k hNb hκ hh hM hu ψ hψ hψ' hM₀ hM₁ hM₂ ρ q hρ hq
  have h4 := (abs_integral_replicas_overlap_mul_sub_le (hκ₀.trans_le hκ)
    (fun j => (hu j).measurable) (fun j => (hu j).nonpos) hVi hVd a b
    (χ := fun d (σ : R → ℝ^N) => ∏ r, ψ r ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ r i))
    (C := |∏ _r : R, M₀|) (Finset.measurable_prod _ fun r _ =>
      (hψ r).continuous.measurable.comp (by fun_prop)) fun d σ => by
        rw [Finset.abs_prod]
        refine le_trans ?_ (le_abs_self _)
        gcongr with r
        exact hM₀ r _).2
  have hc : |if a = b then ρ else q| ≤ Q := abs_ite_le_of_nonneg hq0 hqρ hρQ
  refine (abs_sub_le _ _ _).trans ((add_le_add h4
    (d := Q * (K₂ / Real.sqrt N)) ?_).trans ?_)
  · rw [← mul_sub, abs_mul]
    exact mul_le_mul hc h3 (abs_nonneg _) hQ
  · rw [add_div, mul_div_assoc, mul_div_assoc]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hVle (abs_nonneg _)) _

/-- Three approximations combined. -/
private theorem abs_sub_le_of_eq_add_sub_two_mul {L X T₀ T₁ T₂ X₀ X₁ X₂ e₀ e₁ e₂ : ℝ}
    (hL : L = T₀ + T₁ - 2 * T₂) (h₀ : |T₀ - X₀| ≤ e₀) (h₁ : |T₁ - X₁| ≤ e₁) (h₂ : |T₂ - X₂| ≤ e₂)
    (hX : X = X₀ + X₁ - 2 * X₂) : |L - X| ≤ e₀ + e₁ + 2 * e₂ := by
  rw [abs_le] at h₀ h₁ h₂ ⊢
  constructor <;> linarith only [hL, hX, h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2]

/-- The bounds of the functions in the next estimate. -/
private theorem le_one_add_abs_add_sq {D : ℝ} (hD : 0 ≤ D) :
    D ≤ 1 + |D| + 4 * D ^ 2 ∧ D + D ^ 2 ≤ 1 + |D| + 4 * D ^ 2 ∧
      D + 2 * D ^ 2 ≤ 1 + |D| + 4 * D ^ 2 ∧ D + 4 * D ^ 2 ≤ 1 + |D| + 4 * D ^ 2 ∧
      1 ≤ 1 + |D| + 4 * D ^ 2 := by
  have h1 := le_abs_self D
  have h2 := sq_nonneg D
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [h1, hD, h2]

/-- The field of one constraint times its derivative, after the Gaussian integration by parts. The
averages are written as averages of an overlap and a product over the replicas. -/
private theorem integral_field_mul_deriv_eq {N M : ℕ} {κ h D ρ q : ℝ} (hκ : 0 < κ)
    {u : Fin (M + 1) → ℝ → ℝ} (hu : ∀ j, IsConstraintPotential D (u j))
    {V : Dis[N, M + 1] → ℝ} (hV : Integrable V law[N, M + 1])
    (hVd : ∀ d : Dis[N, M + 1], (∫ σ : ℝ^N, |(N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ| ∂gibbs[κ, h, u, d]) +
      ∫ p : ℝ^N × ℝ^N, |(N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q|
        ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d]) ≤ V d) (k : Fin (M + 1)) (i₀ : Fin 2) :
    ∫ d : Dis[N, M + 1], ∫ σ : Fin 2 → ℝ^N, ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i₀ i) *
          deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ 0 i)
        ∂(Measure.pi fun _ : Fin 2 => gibbs[κ, h, u, d]) ∂law[N, M + 1] =
      (∫ d : Dis[N, M + 1], ∫ σ : Fin 2 → ℝ^N, (N : ℝ)⁻¹ * ⟪σ i₀, σ 0⟫ *
          ∏ r, ![fun x => deriv (deriv (u k)) x + deriv (u k) x ^ 2, fun _ => 1] r
            ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ r i)
        ∂(Measure.pi fun _ : Fin 2 => gibbs[κ, h, u, d]) ∂law[N, M + 1]) +
      (∫ d : Dis[N, M + 1], ∫ σ : Fin 2 → ℝ^N, (N : ℝ)⁻¹ * ⟪σ i₀, σ 1⟫ *
          ∏ r, deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ r i)
        ∂(Measure.pi fun _ : Fin 2 => gibbs[κ, h, u, d]) ∂law[N, M + 1]) -
      2 * ∫ d : Dis[N, M + 1], ∫ σ : Option (Fin 2) → ℝ^N, (N : ℝ)⁻¹ * ⟪σ (some i₀), σ none⟫ *
          ∏ o : Option (Fin 2), o.elim (deriv (u k)) ![deriv (u k), fun _ => 1]
            ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ o i)
        ∂(Measure.pi fun _ : Option (Fin 2) => gibbs[κ, h, u, d]) ∂law[N, M + 1] := by
  let one : ℝ → ℝ := fun _ => 1
  have one1 : deriv one = fun _ => 0 := deriv_const' 1
  obtain ⟨B1, -, -, -, B5⟩ := le_one_add_abs_add_sq (hu k).bound_nonneg
  have hid := integral_integral_field_mul_prod_eq hκ hu hV hVd k
    (ψ := ![deriv (u k), one])
    (Fin.forall_fin_two.2 ⟨(hu k).differentiable_deriv, differentiable_const 1⟩)
    (M₀ := 1 + |D| + 4 * D ^ 2) (M₁ := 1 + |D| + 4 * D ^ 2)
    (Fin.forall_fin_two.2 ⟨fun x => ((hu k).abs_deriv_le x).trans B1,
      fun _ => abs_one.trans_le B5⟩)
    (Fin.forall_fin_two.2 ⟨fun x => ((hu k).abs_deriv_deriv_le x).trans B1,
      fun x => by simpa [one1] using zero_le_one.trans B5⟩) i₀ (fun _ _ => rfl)
  refine Eq.trans ?_ (hid.trans ?_)
  · simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one, mul_one]
  · have E0 : Finset.univ.erase (0 : Fin 2) = {1} := rfl
    have E1 : Finset.univ.erase (1 : Fin 2) = {0} := rfl
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, Fintype.prod_option, E0, E1,
      Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, one1, one, mul_one,
      one_mul, zero_add, Option.elim_none, Option.elim_some, Fintype.card_fin]
    refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (congrArg _ ?_) <;>
      exact integral_congr_ae (ae_of_all _ fun d => integral_congr_ae (ae_of_all _ fun σ => by
        ring))

/-- **The field of one constraint times its derivative.** Let `S` be the field of the constraint
`k`, let `r = 𝔼 a²` and `r̄ = 𝔼 b`, where `a` and `b` are the averages of `u'` and `u'' + u'²` at
the field `√q z + √(ρ - q) ξ` with respect to the density `exp u`. Up to `K / √N`,
`𝔼⟨S u'(S)⟩ = ρ r̄ - q r` for one replica, and `𝔼⟨S(σ²) u'(S(σ¹))⟩ = q r̄ + ρ r - 2 q r` for two
replicas. -/
theorem exists_abs_integral_field_mul_deriv_sub_le (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ (K : ℝ) (N₀ : ℕ), 0 ≤ K ∧ 0 < N₀ ∧
      ∀ (N M : ℕ) (κ h : ℝ) (u : Fin (M + 1) → ℝ → ℝ) (k : Fin (M + 1)),
      N₀ ≤ N → κ₀ ≤ κ → |h| ≤ h₀ → M + 1 ≤ 10 * N → (∀ j, IsConstraintPotential D (u j)) →
      ∀ ρ q : ℝ, ρ = selfOverlap[N, M + 1, κ, h, u] → q = overlap[N, M + 1, κ, h, u] →
      ∀ r rBar : ℝ,
      r = ∫ z, ((∫ ξ, deriv (u k) (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ) *
          Real.exp (u k (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)) /
        ∫ ξ, Real.exp (u k (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)) ^ 2
        ∂(gaussianReal 0 1) →
      rBar = ∫ z, (∫ ξ, (deriv (deriv (u k)) (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ) +
          deriv (u k) (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ) ^ 2) *
          Real.exp (u k (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)) /
        ∫ ξ, Real.exp (u k (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)
        ∂(gaussianReal 0 1) →
      ∀ i₀ : Fin 2,
      |(∫ d : Dis[N, M + 1], ∫ σ : Fin 2 → ℝ^N, ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i₀ i) *
            deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ 0 i)
          ∂(Measure.pi fun _ : Fin 2 => gibbs[κ, h, u, d]) ∂law[N, M + 1]) -
        ((if i₀ = 0 then ρ else q) * rBar + (if i₀ = 1 then ρ else q) * r - 2 * (q * r))| ≤
          K / Real.sqrt N := by
  obtain ⟨K₁, _, N₁, hK₁, _, hN₁, h1⟩ := exists_integral_abs_overlap_sub_mean_le κ₀ h₀ D hκ₀
  let B : ℝ := 1 + |D| + 4 * D ^ 2
  obtain ⟨K₂, N₂, hK₂, hN₂, h2⟩ := exists_abs_integral_replicas_overlap_mul_row_sub_le κ₀ h₀ D hκ₀
    (Fin 2) B B B
  obtain ⟨K₃, N₃, hK₃, hN₃, h3⟩ := exists_abs_integral_replicas_overlap_mul_row_sub_le κ₀ h₀ D hκ₀
    (Option (Fin 2)) B B B
  refine ⟨K₂ + K₂ + 2 * K₃, max N₁ (max N₂ N₃), by positivity, hN₁.trans_le (le_max_left _ _),
    fun N M κ h u k hN hκ hh hM hu ρ q hρ hq r rBar hr hrBar i₀ => ?_⟩
  obtain ⟨hNa, hNb, hNc⟩ : N₁ ≤ N ∧ N₂ ≤ N ∧ N₃ ≤ N := by simpa only [max_le_iff] using hN
  obtain ⟨-, -, -, V, hVi, -, hVd⟩ := h1 N (M + 1) κ h u hNa hκ hh hM hu ρ q hρ hq
  obtain ⟨c1, c2, c3, c4, c5⟩ := (hu k).deriv_two_add_sq fun _ => rfl
  obtain ⟨d1, d2⟩ := (hu k).deriv_bounds
  obtain ⟨B1, B2, B3, B4, B5⟩ := le_one_add_abs_add_sq (hu k).bound_nonneg
  have B6 : 0 ≤ B := zero_le_one.trans B5
  have a1 (x : ℝ) := ((hu k).abs_deriv_le x).trans B1
  have a2 (x : ℝ) := ((hu k).abs_deriv_deriv_le x).trans B1
  have a3 (x : ℝ) := (d2 x).trans B1
  have a4 : |(1 : ℝ)| ≤ B := by rwa [abs_one]
  have hZ (z : ℝ) : ∫ ξ, Real.exp (u k (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ))
      ∂(gaussianReal 0 1) ≠ 0 :=
    (integral_exp_comp_add_gaussianReal_pos (hu k).measurable (hu k).nonpos _ _).ne'
  let one : ℝ → ℝ := fun _ => 1
  have one1 : deriv one = fun _ => 0 := deriv_const' 1
  have one2 : deriv (deriv one) = fun _ => 0 := by rw [one1]; exact deriv_const' 0
  have hone : Differentiable ℝ one := differentiable_const 1
  have hone' : Differentiable ℝ (deriv one) := by rw [one1]; exact differentiable_const 0
  have b0 := h2 N M κ h u k hNb hκ hh hM hu
    ![fun x => deriv (deriv (u k)) x + deriv (u k) x ^ 2, one]
    (Fin.forall_fin_two.2 ⟨c1, hone⟩) (Fin.forall_fin_two.2 ⟨c2, hone'⟩)
    (Fin.forall_fin_two.2 ⟨fun x => (c3 x).trans B2, fun _ => a4⟩)
    (Fin.forall_fin_two.2 ⟨fun x => (c4 x).trans B3, fun x => by simpa [one1] using B6⟩)
    (Fin.forall_fin_two.2 ⟨fun x => (c5 x).trans B4, fun x => by simpa [one2] using B6⟩)
    i₀ 0 ρ q hρ hq
  have b1 := h2 N M κ h u k hNb hκ hh hM hu (fun _ => deriv (u k))
    (fun _ => (hu k).differentiable_deriv) (fun _ => d1) (fun _ => a1) (fun _ => a2) (fun _ => a3)
    i₀ 1 ρ q hρ hq
  have b2 := h3 N M κ h u k hNc hκ hh hM hu
    (fun o => o.elim (deriv (u k)) ![deriv (u k), one])
    (Option.forall.2 ⟨(hu k).differentiable_deriv, Fin.forall_fin_two.2
      ⟨(hu k).differentiable_deriv, hone⟩⟩)
    (Option.forall.2 ⟨d1, Fin.forall_fin_two.2 ⟨d1, hone'⟩⟩)
    (Option.forall.2 ⟨a1, Fin.forall_fin_two.2 ⟨a1, fun _ => a4⟩⟩)
    (Option.forall.2 ⟨a2, Fin.forall_fin_two.2 ⟨a2, fun x => by simpa [one1] using B6⟩⟩)
    (Option.forall.2 ⟨a3, Fin.forall_fin_two.2 ⟨a3, fun x => by simpa [one2] using B6⟩⟩)
    (some i₀) none ρ q hρ hq
  refine (abs_sub_le_of_eq_add_sub_two_mul (integral_field_mul_deriv_eq (hκ₀.trans_le hκ) hu hVi
    hVd k i₀) b0 b1 b2 ?_).trans_eq (by ring)
  simp only [Fin.prod_univ_two, Fintype.prod_option, Matrix.cons_val_zero, Matrix.cons_val_one,
    one, mul_one, one_mul, Option.elim_none, Option.elim_some, div_self (hZ _), hr, hrBar,
    pow_two, reduceCtorEq, ite_false]

end SpinGlasses
