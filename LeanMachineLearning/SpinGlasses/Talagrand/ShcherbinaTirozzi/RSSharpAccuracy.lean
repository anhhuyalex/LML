/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ExpIteratedDeriv
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivDiv
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.GibbsVariance
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ConfinementScaling
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds
import TauCeti.Analysis.Calculus.Deriv.Second

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityFullDisorder
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavitySecondOrder
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityOverlapProductRate
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSAccuracy

/-!
# The Shcherbina--Tirozzi model: Theorem 3.2.14

The replica-symmetric equations hold with accuracy `K/(N+1)` (Talagrand, *Spin Glasses*, Vol. I,
Theorem 3.2.14, Eq. (3.118)). The proof compares the averages at the two ends of the auxiliary
path to second order (Eqs. (3.119) and (3.120)), turns this into estimates of the terms of
Proposition 3.2.1, and integrates the derivative along the cavity path. The estimates are proved
for confinement in a bounded range, where the variance gap is uniform, and then rescaled.

## Main declarations

* `SpinGlasses.exists_abs_sub_shcherbinaTirozziAuxCavity_prod_last_le`: Eq. (3.119).
* `SpinGlasses.exists_abs_shcherbinaTirozziCavity_constraint_sub_rs_le_div`: the replaced terms
  of Proposition 3.2.1 at rate `1/(N+1)`.
* `SpinGlasses.exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div`: Eq. (3.118), for
  any finite set of replicas.
* `SpinGlasses.exists_shcherbinaTirozzi_rsEquations_accuracy_div`: the replica-symmetric
  equations with accuracy `K/(N+1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix NNReal Topology RealInnerProductSpace SpinGlasses.DisorderNotation

namespace SpinGlasses

/-! ### The marked average at the two ends -/

/-- At `v = 1` the auxiliary thermal variable drops out: the marked average is the average of the
cavity system with `M + 1` constraints, with the marks read on the last constraint. -/
theorem shcherbinaTirozziAuxCavityMarked_one {L : Type*} [Fintype L] {n : ℕ} {D : ℝ} {N M : ℕ}
    {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) (q ρ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu₀ : ∀ x, u x ≤ 0)
    (hDu : ∀ x, |deriv u x| ≤ D)
    (hud : ∀ j < n, Differentiable ℝ (iteratedDeriv j u))
    (huD : ∀ j, 1 ≤ j → j ≤ n → ∀ x, |iteratedDeriv j u x| ≤ D)
    {g : (L → ℝ^(N + 1)) → ℝ} (hg : Measurable g) {C_g : ℝ} {m : ℕ}
    (hgb : ∀ σ, |g σ| ≤ C_g * ∏ i, (1 + ‖σ i‖) ^ m) (e : L → ℕ) (he : ∀ i, e i ≤ n) :
    let U (x : ℝ) := Real.exp (u x)
    shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g e 1 =
      ∫ d, ∫ σ : L → ℝ^(N + 1), g σ *
          ∏ i, iteratedDeriv (e i) U cfield[N, t, d.2.1, Fin.last M, σ i] /
            U cfield[N, t, d.2.1, Fin.last M, σ i]
        ∂(Measure.pi fun _ : L => (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 x)
        ∂cavLaw[N, M + 1, r] := by
  intro U
  have hum : Measurable u := hu.continuous.measurable
  have hUm : Measurable U := Real.measurable_exp.comp hum
  obtain ⟨C_U, hC_U, hexp⟩ := exists_abs_iteratedDeriv_exp_comp_le_of_forall_abs_le n D
  obtain ⟨-, hUb⟩ := hexp u hud huD
  let ψ (i : L) (x : ℝ) := iteratedDeriv (e i) U x / U x
  have hψm (i : L) : Measurable (ψ i) := (hUm.iteratedDeriv (e i)).div hUm
  have hψb (i : L) (x : ℝ) : |ψ i x| ≤ C_U := by
    have hpos : 0 < U x := Real.exp_pos (u x)
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact hUb (e i) (he i) x
  have hshared := (integrable_and_integral_shcherbinaTirozziAuxCavity_eq_shared (N := N) (M := M)
    (h := h) hκ r hrr ht₀ ht₁ ⟨zero_le_one, le_rfl⟩ q ρ hu hu₀ hDu hψm hψb hg hgb).2
  refine Eq.trans (Eq.trans ?_ hshared) ?_
  · rfl
  let G (d : CavDis[N, M + 1]) :=
    ∫ σ : L → ℝ^(N + 1), g σ * ∏ i, ψ i cfield[N, t, d.2.1, Fin.last M, σ i]
      ∂(Measure.pi fun _ : L => (volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 x)
  refine (integral_congr_ae (ae_of_all _ fun p => ?_)).trans
    ((integral_fun_fst (ν := gaussianReal 0 1) G).trans (by rw [probReal_univ, one_smul]))
  have hS1 (x : ℝ^(N + 1) × ℝ) : Real.sqrt 1 * cfield[N, t, p.1.2.1, Fin.last M, x.1] +
      Real.sqrt (1 - 1) * (Real.sqrt q * p.2 + Real.sqrt (ρ - q) * x.2) =
        cfield[N, t, p.1.2.1, Fin.last M, x.1] := by
    simp only [Real.sqrt_one, one_mul, sub_self, Real.sqrt_zero, zero_mul, add_zero]
  have hE (x : ℝ^(N + 1) × ℝ) :
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t p.1.1 (fun _ => u)
          (fun j => p.1.2.1 j.castSucc) p.1.2.2 x.1 + u cfield[N, t, p.1.2.1, Fin.last M, x.1] =
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t p.1.1 (fun _ => u) p.1.2.1 p.1.2.2 x.1 +
          (0 : ℝ → ℝ) x.2 := by
    rw [neg_shcherbinaTirozziCavityHamiltonian_succ, Pi.zero_apply, add_zero]
  have h := integral_pi_tilted_prod_add_mul (μ := (volume : Measure (ℝ^(N + 1))))
    (ν := gaussianReal 0 1) (ι := L)
    (fun x => -shcherbinaTirozziCavityHamiltonian κ h r rBar t p.1.1 (fun _ => u) p.1.2.1 p.1.2.2 x)
    (0 : ℝ → ℝ)
    (fun a : L → ℝ^(N + 1) => g a * ∏ i, ψ i cfield[N, t, p.1.2.1, Fin.last M, a i])
    (fun _ => 1)
  dsimp only [G]
  simp only [shcherbinaTirozziAuxGibbs_def, shcherbinaTirozziAuxField_def, hS1, hE]
  simpa using h

/-- At `v = 0` with all orders zero, the thermal variables drop out of the marked average. -/
private theorem shcherbinaTirozziAuxCavityMarked_zero_of_factor {L : Type*} [Fintype L]
    {N M : ℕ} {κ h : ℝ} (r : ℝ≥0) {rBar t q ρ : ℝ} {u : ℝ → ℝ}
    (g : (L → ℝ^(N + 1)) → ℝ) (e : L → ℕ) (k : ℝ → ℝ)
    (hk : ∀ (E : ℝ^(N + 1) → ℝ) (z : ℝ),
      (∫ σ : L → ℝ^(N + 1) × ℝ, g (fun i => (σ i).1) *
          ∏ i, iteratedDeriv (e i) (fun x => Real.exp (u x))
              (Real.sqrt q * z + Real.sqrt (ρ - q) * (σ i).2) /
            Real.exp (u (Real.sqrt q * z + Real.sqrt (ρ - q) * (σ i).2))
        ∂(Measure.pi fun _ : L => ((volume : Measure (ℝ^(N + 1))).prod
          (gaussianReal 0 1)).tilted fun p =>
            E p.1 + u (Real.sqrt q * z + Real.sqrt (ρ - q) * p.2))) =
      k z * ∫ a : L → ℝ^(N + 1), g a
        ∂(Measure.pi fun _ : L => (volume : Measure (ℝ^(N + 1))).tilted E))
    (hkm : Measurable k) :
    shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g e 0 =
      (∫ z, k z ∂(gaussianReal 0 1)) *
        ∫ d, ∫ a : L → ℝ^(N + 1), g a
          ∂(Measure.pi fun _ : L => (volume : Measure (ℝ^(N + 1))).tilted fun x =>
            -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 x)
          ∂((gaussianReal 0 r).prod
            ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
              (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))) := by
  have hz : (∫ w : Fin (N + 1) ⊕ Unit → ℝ, k (w (Sum.inr ()))
      ∂(Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1)) =
      ∫ z, k z ∂(gaussianReal 0 1) :=
    integral_comp_eval (μ := fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1)
      (i := Sum.inr ()) hkm.aestronglyMeasurable
  simp only [shcherbinaTirozziAuxCavityMarked, Real.sqrt_zero, zero_mul, zero_add, sub_zero,
    Real.sqrt_one, one_mul]
  have hk' (d : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)))
      (w : Fin (N + 1) ⊕ Unit → ℝ) :=
    hk (fun x => -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 x)
      (w (Sum.inr ()))
  simp only [hk', integral_mul_const, hz, integral_const_mul]

/-- **Lemma 3.2.7 for marked averages.** At `v = 0`, two marks of order one on distinct replicas
produce the factor `r / α`, and one mark of order two the factor `r̄ / α`, compared with the
average without marks. -/
theorem shcherbinaTirozziAuxCavityMarked_zero_identities {L : Type*} [Fintype L]
    [DecidableEq L] {N M : ℕ} {κ h : ℝ} (r : ℝ≥0) (rBar t q ρ α : ℝ) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u)) (hu₀ : ∀ x, u x ≤ 0)
    (g : (L → ℝ^(N + 1)) → ℝ) :
    (∀ l₁ l₂ : L, l₁ ≠ l₂ →
      α * shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g
          (fun i => if i = l₁ ∨ i = l₂ then 1 else 0) 0 =
        shcherbinaTirozziR u α q (Real.sqrt (ρ - q)) *
          shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g (fun _ => 0) 0) ∧
      ∀ l : L,
        α * shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g
            (fun i => if i = l then 2 else 0) 0 =
          shcherbinaTirozziRBar u α q (Real.sqrt (ρ - q)) *
            shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g (fun _ => 0) 0 := by
  have hum : Measurable u := hu.continuous.measurable
  set c := Real.sqrt (ρ - q) with hc
  let V (y : ℝ) := (∫ ξ, deriv u (y + c * ξ) * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) /
    ∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)
  let W (y : ℝ) := (∫ ξ, (deriv (deriv u) (y + c * ξ) + deriv u (y + c * ξ) ^ 2) *
      Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) /
    ∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)
  have hVm : Measurable fun z => V (Real.sqrt q * z) ^ 2 :=
    (measurable_integral_mul_exp_comp_add_div hum (measurable_deriv u)
      (a := fun z : ℝ => Real.sqrt q * z) (measurable_id.const_mul _) c).pow_const 2
  have hWm : Measurable fun z => W (Real.sqrt q * z) :=
    measurable_integral_mul_exp_comp_add_div hum
      ((measurable_deriv (deriv u)).add ((measurable_deriv u).pow_const 2))
      (a := fun z : ℝ => Real.sqrt q * z) (measurable_id.const_mul _) c
  have hone (x : ℝ) : Real.exp (u x) / Real.exp (u x) = 1 := div_self (Real.exp_pos _).ne'
  have hzero : shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g (fun _ => 0) 0 =
      ∫ d, ∫ a : L → ℝ^(N + 1), g a
        ∂(Measure.pi fun _ : L => (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 x)
        ∂((gaussianReal 0 r).prod
          ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))) := by
    rw [shcherbinaTirozziAuxCavityMarked_zero_of_factor (N := N) (M := M) r g (fun _ => 0)
      (fun _ => 1) (fun E z => by
        simp only [iteratedDeriv_zero, hone, Finset.prod_const_one, mul_one, one_mul]
        exact integral_pi_tilted_prod_gaussian_zero_observable hum hu₀ q _ z g)
      measurable_const]
    simp only [integral_const, probReal_univ, one_smul, one_mul]
  constructor
  · intro l₁ l₂ hne
    rw [hzero, shcherbinaTirozziAuxCavityMarked_zero_of_factor (N := N) (M := M) r g
      (fun i => if i = l₁ ∨ i = l₂ then 1 else 0) (fun z => V (Real.sqrt q * z) ^ 2)
      (fun E z => by
        have hprod (x : L → ℝ) : (∏ i, iteratedDeriv (if i = l₁ ∨ i = l₂ then 1 else 0)
              (fun x => Real.exp (u x)) (x i) / Real.exp (u (x i))) =
            deriv u (x l₁) * deriv u (x l₂) := by
          rw [Fintype.prod_eq_mul l₁ l₂ hne fun i hi => by
            rw [ite_eq_right (not_or.2 hi), iteratedDeriv_zero, hone]]
          simp only [true_or, or_true, ite_true,
            (iteratedDeriv_exp_comp_one_two_div hu hu' _).1]
        have h := integral_pi_tilted_prod_gaussian_zero_deriv_mul (μ := volume) (E := E) hum
          hu₀ q c z hne g
        refine (integral_congr_ae (ae_of_all _ fun σ => ?_)).trans h
        exact (congrArg (g (fun i => (σ i).1) * ·)
          (hprod fun i => Real.sqrt q * z + c * (σ i).2)).trans (mul_comm _ _)) hVm,
      ← mul_assoc]
    rfl
  · intro l
    rw [hzero, shcherbinaTirozziAuxCavityMarked_zero_of_factor (N := N) (M := M) r g
      (fun i => if i = l then 2 else 0) (fun z => W (Real.sqrt q * z))
      (fun E z => by
        have hprod (x : L → ℝ) : (∏ i, iteratedDeriv (if i = l then 2 else 0)
              (fun x => Real.exp (u x)) (x i) / Real.exp (u (x i))) =
            deriv (deriv u) (x l) + deriv u (x l) ^ 2 := by
          rw [Fintype.prod_eq_single l fun i hi => by
            rw [ite_eq_right hi, iteratedDeriv_zero, hone]]
          simp only [ite_true, (iteratedDeriv_exp_comp_one_two_div hu hu' _).2]
        have h := integral_pi_tilted_prod_gaussian_zero_deriv_two (μ := volume) (E := E) hum
          hu₀ q c z l g
        refine (integral_congr_ae (ae_of_all _ fun σ => ?_)).trans h
        exact (congrArg (g (fun i => (σ i).1) * ·)
          (hprod fun i => Real.sqrt q * z + c * (σ i).2)).trans (mul_comm _ _)) hWm,
      ← mul_assoc]
    rfl

/-! ### Equation (3.119) -/

/-- At `v = 0` the marks do not see the spins: they change the average of a spin observable at most
by the product of their bounds. -/
private theorem abs_shcherbinaTirozziAuxCavityMarked_zero_le {L : Type*} [Fintype L] {N M : ℕ}
    (κ h : ℝ) (r : ℝ≥0) (rBar t q ρ : ℝ) {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ x, u x ≤ 0)
    (g : (L → ℝ^(N + 1)) → ℝ) (e : L → ℕ) {B : ℝ}
    (hB : ∀ i x, |iteratedDeriv (e i) (fun y => Real.exp (u y)) x| ≤ B * Real.exp (u x)) :
    |shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g e 0| ≤
      B ^ Fintype.card L *
        |shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g (fun _ => 0) 0| := by
  have hone (x : ℝ) : Real.exp (u x) / Real.exp (u x) = 1 := div_self (Real.exp_pos _).ne'
  rw [shcherbinaTirozziAuxCavityMarked_zero_of_factor (N := N) (M := M) r g (fun _ => 0)
    (fun _ => 1) (fun E z => by
      simp only [iteratedDeriv_zero, hone, Finset.prod_const_one, mul_one, one_mul]
      exact integral_pi_tilted_prod_gaussian_zero_observable hu hu0 q _ z g) measurable_const,
    integral_const, probReal_univ, one_smul, one_mul]
  have h := abs_integral_shcherbinaTirozziAuxCavity_zero_mul_prod_le (N := N) (M := M)
    κ h r rBar t q ρ hu hu0
    (fun i x => iteratedDeriv (e i) (fun y => Real.exp (u y)) x / Real.exp (u x))
    (fun i => ((Real.measurable_exp.comp hu).iteratedDeriv _).div (Real.measurable_exp.comp hu))
    (B := fun _ => B) (fun i x => by
      rw [abs_div, Real.abs_exp, div_le_iff₀ (Real.exp_pos _)]
      exact hB i x) g
  rw [Finset.prod_const, Finset.card_univ] at h
  exact h

/-- The average at `v = 0` of a product of last spins times the centered overlap, whose last term
carries the factor `t`, is of order `1/(N+1)` at the replica-symmetric parameters. -/
private theorem exists_abs_shcherbinaTirozziAuxCavity_zero_prod_last_mul_overlap_le
    (J I : Type) [Fintype J] [DecidableEq J] [Fintype I] (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h t : ℝ) (u : ℝ → ℝ) (ρ q r rBar : ℝ) (a : I → J) (b c : J),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      ρ = ∫ d, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2
          ∂((volume : Measure (ℝ^(N + 1))).tilted fun x =>
            -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 x)
          ∂((Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) =>
            gaussianReal 0 1).prod (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)) →
      q = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ k, (∫ x, x k ∂((volume : Measure (ℝ^(N + 1))).tilted fun x =>
            -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 x)) ^ 2
          ∂((Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) =>
            gaussianReal 0 1).prod (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)) →
      r = shcherbinaTirozziR u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      |shcherbinaTirozziAuxCavityMarked N M κ h r.toNNReal rBar t q ρ u
        (fun σ => (∏ z, σ (a z) (Fin.last N)) *
          (cavOverlap[N, t, σ b, σ c] - if b = c then ρ else q)) (fun _ => 0) 0| ≤
        K / ((N : ℝ) + 1) := by
  obtain ⟨Q, -, hphys⟩ := exists_shcherbinaTirozziCavity_rsParameters_bounds κ₀ h₀ D hκ₀
  obtain ⟨K_c, hK_c, hcmp⟩ := exists_abs_sub_shcherbinaTirozziAuxCavity_prod_last_mul_overlap_le
    (R := J) I κ₀ h₀ D (10 * D ^ 2) (10 * (2 * D ^ 2 + D)) hκ₀
  obtain ⟨K_A, hK_A, hover⟩ :=
    exists_abs_integral_shcherbinaTirozziCavity_prod_last_mul_overlap_sub_le J I κ₀ h₀ D hκ₀
  obtain ⟨K_s, hK_s, hsite⟩ :=
    exists_abs_integral_shcherbinaTirozziCavity_prod_last_mul_truncated_sub_le I κ₀ h₀ D
      (10 * D ^ 2) hκ₀
  refine ⟨K_c + (K_s + K_A), by positivity, fun N M κ h t u ρ q r rBar a b c hκ hh ht hM hN hconc
    hu0 huD hud huDk hρ hq hr hrBar => ?_⟩
  obtain ⟨⟨hu1, hu2, -⟩, hD1, hD2, -⟩ :=
    differentiable_and_norm_deriv_le_of_iteratedDeriv_four hud huDk
  obtain ⟨-, ⟨-, hrr, hrR, hdiff⟩, -⟩ := hphys N M κ h u ρ q r rBar hκ hh hM hconc hu0 huD hu1 hu2
    hD1 hD2 hρ hq hr hrBar
  have h01 := hcmp hκ hh r.toNNReal hrr hrR hdiff ht hM hN hconc hu0 huD hu1 hu2 hD1 hD2 a b c
  have h2 := hover N M κ h t u a b c hκ hh ht hM hN hconc hu0 huD hud huDk
  dsimp only at h01 h2
  rw [← hρ, ← hq] at h01 h2
  rw [← hr, ← hrBar] at h2
  have hs := hsite N M κ h t t (if b = c then ρ else q) rBar r.toNNReal u a b c hκ hh ht ht hrr hrR
    ((Nat.le_succ M).trans hM) hconc hu0 hu1 hu2 hD1 hD2
  obtain ⟨T, -, hT, hTi⟩ := exists_contraction_inner_eq_truncated N ht.1 ht.2
  have hb (σ : J → ℝ^(N + 1)) := abs_mul_le_mul_prod_one_add_norm_pow
    (abs_prod_apply_le_prod_one_add_norm_pow (j := Fin.last N) σ a)
    (abs_scaled_inner_sub_le_prod_one_add_norm hT ((N : ℝ) + 1)⁻¹ (if b = c then ρ else q) b c σ)
  simp only [hTi] at hb
  have hone := shcherbinaTirozziAuxCavityMarked_one (n := 0) (D := D) (N := N) (M := M) (h := h)
    (hκ₀.trans_le hκ) r.toNNReal hrr ht.1 ht.2 q ρ hu1 hu0 hD1
    (fun j hj => absurd hj (Nat.not_lt_zero j)) (fun j h1 h0 => absurd (h1.trans h0) (by omega))
    (by fun_prop) hb (fun _ => 0) (fun _ => le_rfl)
  simp only [iteratedDeriv_zero, div_self (Real.exp_pos _).ne', Finset.prod_const_one, mul_one]
    at hone
  rw [← hone] at hs
  have h1 := (abs_sub_abs_le_abs_sub _ _).trans hs
  have h0 := (abs_sub_abs_le_abs_sub _ _).trans ((abs_sub_comm _ _).trans_le h01)
  rw [add_div, add_div]
  linarith

/-- **Eq. (3.119).** For a product of last spins and marks of total order at most two, the
marked auxiliary average changes by order `1/(N+1)` between `v = 0` and `v = 1`, at the
replica-symmetric parameters and for confinement in a bounded range. -/
theorem exists_abs_sub_shcherbinaTirozziAuxCavity_prod_last_le
    (R I : Type) [Fintype R] [Fintype I] (κ₀ κ₁ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h t : ℝ) (u : ℝ → ℝ) (a : I → R) (d : R → ℕ),
      κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) → (∑ i, d i ≤ 2) →
      let P_full := (Measure.pi fun _ : Fin (M + 1) =>
        Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      let G_full (p : (Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziHamiltonian κ h (fun _ => u) p.1 p.2 x
      let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
      let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ k, (∫ x, x k ∂(G_full p)) ^ 2 ∂P_full
      let r := shcherbinaTirozziR u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q))
      let rBar := shcherbinaTirozziRBar u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q))
      let J := shcherbinaTirozziAuxCavityMarked N M κ h r.toNNReal rBar t q ρ u
        (fun σ => ∏ z, σ (a z) (Fin.last N)) d
      |J 1 - J 0| ≤ K / ((N : ℝ) + 1) := by
  classical
  obtain ⟨Q, -, hphys⟩ := exists_shcherbinaTirozziCavity_rsParameters_bounds κ₀ h₀ D hκ₀
  obtain ⟨K_t, hK_t, htaylor⟩ :=
    exists_abs_sub_sub_shcherbinaTirozziAuxCavity_prod_last_le_of_confinement_le (R := R) I
      κ₀ κ₁ h₀ D (10 * D ^ 2) (10 * (2 * D ^ 2 + D)) hκ₀
  obtain ⟨K₀, hK₀, hzero⟩ :=
    exists_abs_shcherbinaTirozziAuxCavity_zero_prod_last_mul_overlap_le (Option (Option R)) I
      κ₀ h₀ D hκ₀
  obtain ⟨C_U, hC_U, hexp⟩ := exists_abs_iteratedDeriv_exp_comp_le_of_forall_abs_le 4 D
  have hC : 0 ≤ C_U ^ Fintype.card (Option (Option R)) := pow_nonneg (zero_le_one.trans hC_U) _
  refine ⟨K_t + Fintype.card R * (2 * Fintype.card R + 1) *
    (C_U ^ Fintype.card (Option (Option R)) * K₀), by positivity, ?_⟩
  intro N M κ h t u a d hκ hκ₁ hh ht hM hN hconc hu0 huD hud huDk hd P_full G_full ρ q r rBar J
  have hκpos := hκ₀.trans_le hκ
  obtain ⟨⟨hu1, hu2, -⟩, hD1, hD2, -⟩ :=
    differentiable_and_norm_deriv_le_of_iteratedDeriv_four hud huDk
  obtain ⟨⟨hq0, -, -⟩, ⟨-, hrr, hrR, hdiff⟩, -⟩ := hphys N M κ h u ρ q r rBar hκ hh hM hconc hu0
    huD hu1 hu2 hD1 hD2 rfl rfl rfl rfl
  have hgap : 0 < ρ - q := (inv_pos.2 (add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg ((abs_nonneg _).trans (hD1 0)) (by positivity)))).trans_le
      (inv_confinement_add_load_le_shcherbinaTirozzi_overlap_sub (N := N) (M := M + 1)
        (h := h) hκpos hM hu1 hu2 hu0 hD1 hD2)
  have hd2 (i : R) : d i ≤ 2 :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)).trans hd
  obtain ⟨-, hlim⟩ := hasDerivWithinAt_zero_shcherbinaTirozziAuxCavityMarked (R := R) (n := 2)
    (D := D) (N := N) (M := M) (h := h) hκpos r.toNNReal hrr ht.1 ht.2 hu0 hud huDk
    (f := fun σ => ∏ z, σ (a z) (Fin.last N)) (by fun_prop)
    (abs_prod_apply_le_prod_one_add_norm_pow · a) d hd2 hq0 hgap
  have h120 := htaylor hκ hκ₁ hh r.toNNReal hrr hrR hdiff ht hM hN hconc hu0 huD hud huDk a d hd _
    hlim
  -- bound the derivative at zero
  have hterm (b c : Option (Option R)) := (abs_shcherbinaTirozziAuxCavityMarked_zero_le (N := N)
    (M := M) κ h r.toNNReal rBar t q ρ hu1.continuous.measurable hu0
    (fun σ => (∏ z, σ (some (some (a z))) (Fin.last N)) *
      (cavOverlap[N, t, σ b, σ c] - if b = c then ρ else q))
    (fun i => Option.elim' 0 (Option.elim' 0 d) i + (if i = b then 1 else 0) +
      (if i = c then 1 else 0))
    (fun i x => (hexp u hud huDk).2 _ (elim'_add_ite_add_ite_le hd2 b c i) x)).trans
    (mul_le_mul_of_nonneg_left (hzero N M κ h t u ρ q r rBar (fun z => some (some (a z))) b c hκ hh
      ht hM hN hconc hu0 huD hud huDk rfl rfl rfl rfl) hC)
  have hsum := Finset.abs_sum_le_sum_of_abs_le _ fun b (_ : b ∈ Finset.univ) =>
    Finset.abs_sum_le_sum_of_abs_le _ fun c (_ : c ∈ Finset.univ) =>
      (abs_mul (replicaPairCoeff R b c) _).trans_le
        (mul_le_mul_of_nonneg_left (hterm b c) (abs_nonneg _))
  simp_rw [← Finset.sum_mul] at hsum
  rw [sum_sum_abs_replicaPairCoeff] at hsum
  have hsum := mul_le_mul_of_nonneg_left hsum (one_half_pos (α := ℝ)).le
  have h := (abs_sub_abs_le_abs_sub _ _).trans h120
  rw [abs_mul, abs_of_pos (one_half_pos (α := ℝ))] at h
  refine (sub_le_iff_le_add.1 h).trans ((add_le_add_right hsum _).trans_eq ?_)
  ring

/-! ### The terms of Proposition 3.2.1 -/

/-- The two replaced terms of Proposition 3.2.1, for a product of last spins, with an error of
order `1/(N+1)`. -/
theorem exists_abs_shcherbinaTirozziCavity_constraint_sub_rs_le_div
    (R I : Type) [Fintype R] [Fintype I] (κ₀ κ₁ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h t : ℝ) (u : ℝ → ℝ) (a : I → R),
      κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      let P_full := (Measure.pi fun _ : Fin (M + 1) =>
        Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      let G_full (p : (Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziHamiltonian κ h (fun _ => u) p.1 p.2 x
      let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
      let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ k, (∫ x, x k ∂(G_full p)) ^ 2 ∂P_full
      let α := ((M : ℝ) + 1) / ((N : ℝ) + 1)
      let r := shcherbinaTirozziR u α q (Real.sqrt (ρ - q))
      let rBar := shcherbinaTirozziRBar u α q (Real.sqrt (ρ - q))
      let G (d : CavDis[N, M + 1]) := Measure.pi fun _ : R =>
        (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar t d.1 (fun _ => u) d.2.1 d.2.2 x
      let law := cavLaw[N, M + 1, r.toNNReal]
      let g (σ : R → ℝ^(N + 1)) := ∏ z, σ (a z) (Fin.last N)
      (∀ l : R,
        |α * (∫ d, ∫ σ, g σ * (deriv (deriv u) cfield[N, t, d.2.1, Fin.last M, σ l] +
              deriv u cfield[N, t, d.2.1, Fin.last M, σ l] ^ 2) ∂(G d) ∂law) -
          rBar * ∫ d, ∫ σ, g σ ∂(G d) ∂law| ≤ K / ((N : ℝ) + 1)) ∧
      ∀ l₁ l₂ : R, l₁ ≠ l₂ →
        |α * (∫ d, ∫ σ, g σ * (deriv u cfield[N, t, d.2.1, Fin.last M, σ l₁] *
              deriv u cfield[N, t, d.2.1, Fin.last M, σ l₂]) ∂(G d) ∂law) -
          r * ∫ d, ∫ σ, g σ ∂(G d) ∂law| ≤ K / ((N : ℝ) + 1) := by
  classical
  obtain ⟨Q, -, hphys⟩ := exists_shcherbinaTirozziCavity_rsParameters_bounds κ₀ h₀ D hκ₀
  set B_r : ℝ := 10 * D ^ 2 with hB_r
  set B_diff : ℝ := 10 * (2 * D ^ 2 + D) with hB_diff
  obtain ⟨K₁, hK₁, h119⟩ :=
    exists_abs_sub_shcherbinaTirozziAuxCavity_prod_last_le R I κ₀ κ₁ h₀ D hκ₀
  refine ⟨(10 + 2 * |B_r| + |B_diff|) * K₁, by positivity, ?_⟩
  intro N M κ h t u a hκ hκ₁ hh ht hM hN hconc hu0 huD hud huDk P_full G_full ρ q α r rBar G law
    g
  have hκpos := hκ₀.trans_le hκ
  have hn : 0 < (N : ℝ) + 1 := by positivity
  obtain ⟨⟨hu1, hu2, -⟩, hD1, hD2, -⟩ :=
    differentiable_and_norm_deriv_le_of_iteratedDeriv_four hud huDk
  obtain ⟨-, ⟨hcoe, hrr', hrR, hdiff⟩, -⟩ := hphys N M κ h u ρ q r rBar hκ hh hM hconc hu0 huD hu1
    hu2 hD1 hD2 rfl rfl rfl rfl
  have hr0 : 0 ≤ r := r.toNNReal.coe_nonneg.trans_eq hcoe
  have hrr := hrr'.trans_eq hcoe
  rw [hcoe] at hrR hdiff
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hα10 : α ≤ 10 := by
    dsimp only [α]
    rw [div_le_iff₀ hn]
    exact_mod_cast hM
  have hrabs : |r| ≤ |B_r| := by
    rw [abs_of_nonneg hr0]
    exact hrR.trans (le_abs_self _)
  have hrBarabs : |rBar| ≤ |B_r| + |B_diff| := by
    have h : rBar = r - (r - rBar) := by ring
    rw [h]
    refine (abs_sub _ _).trans (add_le_add hrabs ?_)
    rw [abs_of_nonneg (sub_nonneg.2 hrr)]
    exact hdiff.trans (le_abs_self _)
  have hgm : Measurable g := Finset.measurable_prod _ fun z _ =>
    (PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).measurable.comp
      (measurable_pi_apply (a z))
  have hgb (σ : R → ℝ^(N + 1)) : |g σ| ≤ 1 * ∏ k, (1 + ‖σ k‖) ^ Fintype.card I :=
    abs_prod_apply_le_prod_one_add_norm_pow σ a
  let J (e : R → ℕ) (v : ℝ) :=
    shcherbinaTirozziAuxCavityMarked N M κ h r.toNNReal rBar t q ρ u g e v
  have hstep (e : R → ℕ) (he : ∑ i, e i ≤ 2) : |J e 1 - J e 0| ≤ K₁ / ((N : ℝ) + 1) :=
    h119 N M κ h t u a e hκ hκ₁ hh ht hM hN hconc hu0 huD hud huDk he
  have h0 : |J (fun _ => 0) 1 - J (fun _ => 0) 0| ≤ K₁ / ((N : ℝ) + 1) := hstep _ (by simp)
  have hone (e : R → ℕ) (he : ∀ i, e i ≤ 2) :=
    shcherbinaTirozziAuxCavityMarked_one (n := 2) (D := D) (N := N) (M := M) (h := h) hκpos
      r.toNNReal hrr' ht.1 ht.2 q ρ hu1 hu0 hD1 (fun j hj => hud j (by omega))
      (fun j h1 hj => huDk j h1 (by omega)) hgm hgb e he
  have hmark1 (x : ℝ) : Real.exp (u x) / Real.exp (u x) = 1 := div_self (Real.exp_pos _).ne'
  have hJ0 : J (fun _ => 0) 1 = ∫ d, ∫ σ, g σ ∂(G d) ∂law := by
    have h := hone (fun _ => 0) (fun _ => Nat.zero_le _)
    simp only [iteratedDeriv_zero, hmark1, Finset.prod_const_one, mul_one] at h
    exact h
  have hid := shcherbinaTirozziAuxCavityMarked_zero_identities (N := N) (M := M) (κ := κ)
    (h := h) r.toNNReal rBar t q ρ α hu1 hu2 hu0 g
  -- combine the two ends
  have hcombine (e : R → ℕ) (he : ∑ i, e i ≤ 2) (c B : ℝ) (hc : |c| ≤ B)
      (hz : α * J e 0 = c * J (fun _ => 0) 0) :
      |α * J e 1 - c * J (fun _ => 0) 1| ≤ (10 + B) * (K₁ / ((N : ℝ) + 1)) := by
    have h : α * J e 1 - c * J (fun _ => 0) 1 =
        α * (J e 1 - J e 0) - c * (J (fun _ => 0) 1 - J (fun _ => 0) 0) := by
      linear_combination hz
    rw [h, add_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hα0]
      exact mul_le_mul hα10 (hstep e he) (abs_nonneg _) (by norm_num)
    · exact abs_mul_le_mul_of_abs_le hc h0
  have hKn : 0 ≤ K₁ / ((N : ℝ) + 1) := div_nonneg hK₁ hn.le
  have hfinal (B : ℝ) (hB : B ≤ 2 * |B_r| + |B_diff|) :
      (10 + B) * (K₁ / ((N : ℝ) + 1)) ≤
        (10 + 2 * |B_r| + |B_diff|) * K₁ / ((N : ℝ) + 1) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hKn
  constructor
  · intro l
    have he : ∑ i : R, (if i = l then 2 else 0) ≤ 2 := by simp
    have he' (i : R) : (if i = l then 2 else 0) ≤ 2 := by split <;> omega
    have hJ : J (fun i => if i = l then 2 else 0) 1 =
        ∫ d, ∫ σ, g σ * (deriv (deriv u) cfield[N, t, d.2.1, Fin.last M, σ l] +
          deriv u cfield[N, t, d.2.1, Fin.last M, σ l] ^ 2) ∂(G d) ∂law := by
      have h := hone _ he'
      have hprod (x : R → ℝ) : (∏ i, iteratedDeriv (if i = l then 2 else 0)
            (fun x => Real.exp (u x)) (x i) / Real.exp (u (x i))) =
          deriv (deriv u) (x l) + deriv u (x l) ^ 2 := by
        rw [Fintype.prod_eq_single l fun i hi => by
          rw [ite_eq_right hi, iteratedDeriv_zero, hmark1]]
        simp only [ite_true, (iteratedDeriv_exp_comp_one_two_div hu1 hu2 _).2]
      refine h.trans (integral_congr_ae (ae_of_all _ fun d =>
        integral_congr_ae (ae_of_all _ fun σ => ?_)))
      exact congrArg (g σ * ·) (hprod fun i => cfield[N, t, d.2.1, Fin.last M, σ i])
    rw [← hJ, ← hJ0]
    refine (hcombine _ he rBar _ hrBarabs ((hid.2 l))).trans (hfinal _ ?_)
    linarith [abs_nonneg B_r]
  · intro l₁ l₂ hne
    have he : ∑ i : R, (if i = l₁ ∨ i = l₂ then 1 else 0) ≤ 2 := by
      rw [Fintype.sum_eq_add l₁ l₂ hne fun i hi => ite_eq_right (not_or.2 hi)]
      simp
    have he' (i : R) : (if i = l₁ ∨ i = l₂ then 1 else 0) ≤ 2 := by split <;> omega
    have hJ : J (fun i => if i = l₁ ∨ i = l₂ then 1 else 0) 1 =
        ∫ d, ∫ σ, g σ * (deriv u cfield[N, t, d.2.1, Fin.last M, σ l₁] *
          deriv u cfield[N, t, d.2.1, Fin.last M, σ l₂]) ∂(G d) ∂law := by
      have h := hone _ he'
      have hprod (x : R → ℝ) : (∏ i, iteratedDeriv (if i = l₁ ∨ i = l₂ then 1 else 0)
            (fun x => Real.exp (u x)) (x i) / Real.exp (u (x i))) =
          deriv u (x l₁) * deriv u (x l₂) := by
        rw [Fintype.prod_eq_mul l₁ l₂ hne fun i hi => by
          rw [ite_eq_right (not_or.2 hi), iteratedDeriv_zero, hmark1]]
        simp only [true_or, or_true, ite_true, (iteratedDeriv_exp_comp_one_two_div hu1 hu2 _).1]
      refine h.trans (integral_congr_ae (ae_of_all _ fun d =>
        integral_congr_ae (ae_of_all _ fun σ => ?_)))
      exact congrArg (g σ * ·) (hprod fun i => cfield[N, t, d.2.1, Fin.last M, σ i])
    rw [← hJ, ← hJ0]
    refine (hcombine _ he r _ hrabs (hid.1 l₁ l₂ hne)).trans (hfinal _ ?_)
    linarith [abs_nonneg B_r, abs_nonneg B_diff]

/-! ### Theorem 3.2.14 -/

/-- The increment between `t = 0` and `t = 1` of the product of two last spins, read on any two
of finitely many replicas, is of order `1/(N+1)`. -/
private theorem exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div_of_eight_le
    (R : Type) [Fintype R] [LinearOrder R] (κ₀ κ₁ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : ℝ → ℝ) (b : Fin 2 → R),
      κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      let P_full := (Measure.pi fun _ : Fin (M + 1) =>
        Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      let G_full (p : (Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziHamiltonian κ h (fun _ => u) p.1 p.2 x
      let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
      let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ k, (∫ x, x k ∂(G_full p)) ^ 2 ∂P_full
      let α := ((M : ℝ) + 1) / ((N : ℝ) + 1)
      let r := shcherbinaTirozziR u α q (Real.sqrt (ρ - q))
      let rBar := shcherbinaTirozziRBar u α q (Real.sqrt (ρ - q))
      let φ (s : ℝ) := ∫ d, ∫ σ : R → ℝ^(N + 1), σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
        ∂(Measure.pi fun _ : R => (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar s d.1 (fun _ => u) d.2.1 d.2.2 x)
        ∂cavLaw[N, M + 1, r.toNNReal]
      |φ 1 - φ 0| ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨Q, -, hphys⟩ := exists_shcherbinaTirozziCavity_rsParameters_bounds κ₀ h₀ D hκ₀
  obtain ⟨K₁, hK₁, hone⟩ :=
    exists_abs_shcherbinaTirozziCavity_constraint_sub_rs_le_div (Option R) (Fin 2 ⊕ Fin 2)
      κ₀ κ₁ h₀ D hκ₀
  obtain ⟨K₂, hK₂, htwo⟩ :=
    exists_abs_shcherbinaTirozziCavity_constraint_sub_rs_le_div (Option (Option R))
      (Fin 2 ⊕ Fin 2) κ₀ κ₁ h₀ D hκ₀
  set n₀ : ℝ := (Fintype.card R : ℝ) with hn₀
  set K : ℝ := (n₀ + 1) * K₁ + 3 * (n₀ + 1) ^ 2 * K₂ with hK
  refine ⟨K, by dsimp only [K, n₀]; positivity, ?_⟩
  intro N M κ h u b hκ hκ₁ hh hM hN hconc hu0 huD hud huDk P_full G_full ρ q α r rBar φ
  have hκpos := hκ₀.trans_le hκ
  obtain ⟨⟨hu1, hu2, -⟩, hD1, hD2, -⟩ :=
    differentiable_and_norm_deriv_le_of_iteratedDeriv_four hud huDk
  obtain ⟨-, ⟨hcoe, hrr', -⟩, -⟩ := hphys N M κ h u ρ q r rBar hκ hh hM hconc hu0 huD hu1 hu2 hD1
    hD2 rfl rfl rfl rfl
  have hr0 : 0 ≤ r := r.toNNReal.coe_nonneg.trans_eq hcoe
  have hrr := hrr'.trans_eq hcoe
  let f (σ : R → ℝ^(N + 1)) := σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
  have hlast (k : R) : Measurable fun σ : R → ℝ^(N + 1) => σ k (Fin.last N) := by
    fun_prop
  have hfm : Measurable f := (hlast (b 0)).mul (hlast (b 1))
  have hf (σ : R → ℝ^(N + 1)) : f σ = ∏ z : Fin 2, σ (b z) (Fin.last N) := by
    simp only [f, Fin.prod_univ_two]
  have hfb (σ : R → ℝ^(N + 1)) : |f σ| ≤ 1 * ∏ k, (1 + ‖σ k‖) ^ Fintype.card (Fin 2) := by
    rw [hf]
    exact abs_prod_apply_le_prod_one_add_norm_pow σ b
  have hder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ∃ d, HasDerivAt φ d t ∧ |d| ≤ K / ((N : ℝ) + 1) := by
    have hmain := exists_hasDerivAt_shcherbinaTirozziCavity_abs_le_of_constraint_estimates
      (R_rep := R) (N := N) (M := M) (h := h) (E₁ := K₁ / ((N : ℝ) + 1))
      (E₂ := K₂ / ((N : ℝ) + 1)) hκpos hr0 hrr ht.1 ht.2 hu0 hu1 hu2 hD1 hD2 hfm hfb
    obtain ⟨d, hd, hdb⟩ := hmain
      (fun o => by
        have h := (hone N M κ h t u (Sum.elim (fun z => some (b z)) ![o, o]) hκ hκ₁ hh
          (Ioo_subset_Icc_self ht) hM hN hconc hu0 huD hud huDk).1 o
        have hg (σ : Option R → ℝ^(N + 1)) :
            (∏ z : Fin 2 ⊕ Fin 2, σ (Sum.elim (fun z => some (b z)) ![o, o] z) (Fin.last N)) =
              f (fun l => σ (some l)) * (σ o) (Fin.last N) ^ 2 := by
          simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, f, sq]
        simp only [hg] at h
        refine le_of_eq_of_le (congrArg abs (congrArg₂ (· - ·) (congrArg (α * ·) ?_) rfl)) h
        refine integral_congr_ae (ae_of_all _ fun d =>
          integral_congr_ae (ae_of_all _ fun σ => ?_))
        dsimp only
        ring)
      (fun x y hxy => by
        have h := (htwo N M κ h t u (Sum.elim (fun z => some (some (b z))) ![x, y]) hκ hκ₁ hh
          (Ioo_subset_Icc_self ht) hM hN hconc hu0 huD hud huDk).2 x y hxy
        have hg (σ : Option (Option R) → ℝ^(N + 1)) :
            (∏ z : Fin 2 ⊕ Fin 2,
                σ (Sum.elim (fun z => some (some (b z))) ![x, y] z) (Fin.last N)) =
              f (fun l => σ (some (some l))) *
                ((σ x) (Fin.last N) * (σ y) (Fin.last N)) := by
          simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, f]
        simp only [hg] at h
        refine le_of_eq_of_le (congrArg abs (congrArg₂ (· - ·) (congrArg (α * ·) ?_) rfl)) h
        refine integral_congr_ae (ae_of_all _ fun d =>
          integral_congr_ae (ae_of_all _ fun σ => ?_))
        dsimp only
        ring)
    refine ⟨d, hd, hdb.trans_eq ?_⟩
    rw [hK, hn₀]
    ring
  have hcont : ContinuousOn φ (Icc 0 1) :=
    continuousOn_integral_integral_pi_shcherbinaTirozziCavity (N := N) (M := M + 1) (R := R)
      (h := h) hκpos r.toNNReal hrr' hu0 hu1 hD1 hfm hfb
  have hmv := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hcont hder
    (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rwa [sub_zero, abs_one, mul_one] at hmv

/-- The increment between `t = 0` and `t = 1` of a product of two last spins is of order
`1/(N+1)`, for confinement in a bounded range, any number of spins and any number of
constraints. -/
private theorem exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div_of_le
    (R : Type) [Fintype R] [LinearOrder R] (κ₀ κ₁ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : ℝ → ℝ) (b : Fin 2 → R),
      κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      let P_full := (Measure.pi fun _ : Fin M =>
        Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      let G_full (p : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziHamiltonian κ h (fun _ => u) p.1 p.2 x
      let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
      let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ k, (∫ x, x k ∂(G_full p)) ^ 2 ∂P_full
      let r := shcherbinaTirozziR u (M / (N + 1)) q (Real.sqrt (ρ - q))
      let rBar := shcherbinaTirozziRBar u (M / (N + 1)) q (Real.sqrt (ρ - q))
      let Gc (s : ℝ) (d : CavDis[N, M]) := (volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar s d.1 (fun _ => u) d.2.1 d.2.2 x
      let law := cavLaw[N, M, r.toNNReal]
      |(∫ d, ∫ σ : R → ℝ^(N + 1), σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
            ∂(Measure.pi fun _ : R => Gc 1 d) ∂law) -
        ∫ d, ∫ σ : R → ℝ^(N + 1), σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
            ∂(Measure.pi fun _ : R => Gc 0 d) ∂law| ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨Q, -, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  obtain ⟨K₁, hK₁, h₁⟩ :=
    exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div_of_eight_le R κ₀ κ₁ h₀ D hκ₀
  obtain ⟨K_m, hK_m, hmom⟩ :=
    exists_integral_shcherbinaTirozziCavity_prod_last_sq_le (Fin 2) κ₀ h₀ D (10 * D ^ 2) hκ₀
  set K : ℝ := max K₁ (16 * (1 + K_m)) with hK
  have hK0 : 0 ≤ K := hK₁.trans (le_max_left _ _)
  refine ⟨K, hK0, ?_⟩
  intro N M κ h u b hκ hκ₁ hh hM hconc hu0 huD hud huDk P_full G_full ρ q r rBar Gc law
  have hκpos := hκ₀.trans_le hκ
  have hn : 0 < (N : ℝ) + 1 := by positivity
  obtain ⟨⟨hu1, hu2, -⟩, hD1, hD2, -⟩ :=
    differentiable_and_norm_deriv_le_of_iteratedDeriv_four hud huDk
  have hum : Measurable u := hu1.continuous.measurable
  have hgrow := neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hD1 huD
  obtain ⟨-, -, -, hr0, hrR, hrr, -⟩ :
      0 ≤ q ∧ q ≤ ρ ∧ ρ ≤ Q ∧ 0 ≤ r ∧ r ≤ 10 * D ^ 2 ∧ rBar ≤ r ∧
        r - rBar ≤ 10 * (2 * D ^ 2 + D) :=
    hphys N M κ h D u hκ hh hM hconc hu0 hgrow hu1 hu2 hD1 hD2
  have hr_coe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr0
  have hrr' : rBar ≤ (r.toNNReal : ℝ) := by rwa [hr_coe]
  have hrR' : (r.toNNReal : ℝ) ≤ 10 * D ^ 2 := by rwa [hr_coe]
  rcases M with _ | M
  · have hr_zero : r = 0 := by dsimp only [r, shcherbinaTirozziR]; simp
    have hrBar_zero : rBar = 0 := by dsimp only [rBar, shcherbinaTirozziRBar]; simp
    rw [integral_apply_shcherbinaTirozziCavity_sub_eq_zero_of_no_constraint (N := N) κ h u
      (show r.toNNReal = 0 by rw [hr_zero, Real.toNNReal_zero]) hrBar_zero 1 0
      fun μ => ∫ σ : R → ℝ^(N + 1), σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
        ∂(Measure.pi fun _ : R => μ), abs_zero]
    exact div_nonneg hK0 hn.le
  by_cases hN : 8 ≤ N + 1
  swap
  -- for fewer than eight spins both averages are bounded
  · have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        |∫ d, ∫ σ : R → ℝ^(N + 1), ∏ z, σ (b z) (Fin.last N)
          ∂(Measure.pi fun _ : R => Gc s d) ∂law| ≤ 1 + K_m := by
      have hm := hmom (J := R) N M κ h s rBar r.toNNReal u D b hκ hh hs hrr' hrR'
        (by omega) hconc hu0 hu1 hu2 hD1 hD2
      exact (abs_integral_shcherbinaTirozziCavity_le_sqrt_integral_sq (N := N) (M := M + 1) (h := h)
        hκpos r.toNNReal hrr' hs hu0 hu1 hD1
        (f := fun σ : R → ℝ^(N + 1) => ∏ z, σ (b z) (Fin.last N)) (by fun_prop)
        (abs_prod_apply_le_prod_one_add_norm_pow · b)).trans
          ((Real.sqrt_le_sqrt hm).trans (Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩))
    have hsmall : 2 * (1 + K_m) ≤ K / ((N : ℝ) + 1) := by
      rw [le_div_iff₀ hn]
      have hN8 : (N : ℝ) + 1 ≤ 8 := by exact_mod_cast (show N + 1 ≤ 8 by omega)
      refine le_trans ?_ (le_max_right K₁ _)
      nlinarith
    have h1 := hbound 1 ⟨zero_le_one, le_rfl⟩
    have h0 := hbound 0 ⟨le_rfl, zero_le_one⟩
    simp only [Fin.prod_univ_two] at h1 h0
    exact (abs_sub _ _).trans ((add_le_add h1 h0).trans ((two_mul _).symm.trans_le hsmall))
  · have hA := h₁ N M κ h u b hκ hκ₁ hh hM hN hconc hu0 huD hud huDk
    simp only [← Nat.cast_add_one M] at hA
    exact hA.trans (div_le_div_of_nonneg_right (le_max_left _ _) hn.le)

/-- Rescaling the spins by `√κ` produces a model with confinement one. Its hypotheses hold with
constants depending only on a lower bound for `κ`, and its replica-symmetric parameters are
the rescaled ones. -/
private theorem shcherbinaTirozzi_confinement_one_data {N M : ℕ} {κ₀ κ h₀ h D : ℝ}
    (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hh : |h| ≤ h₀) {u : ℝ → ℝ} (hconc : ConcaveOn ℝ univ u)
    (hu0 : ∀ x, u x ≤ 0) (huD : -D ≤ u 0)
    (hud : ∀ j < 4, Differentiable ℝ (iteratedDeriv j u))
    (huDk : ∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) :
    let L := max 1 κ₀⁻¹
    let D' := |D| * L ^ 4
    let u' (y : ℝ) := u (y / Real.sqrt κ)
    let h' := h / Real.sqrt κ
    (|h'| ≤ h₀ * L ∧ ConcaveOn ℝ univ u' ∧ (∀ x, u' x ≤ 0) ∧ -D' ≤ u' 0 ∧
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u')) ∧
      ∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u' x| ≤ D') ∧
    let P := (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    let ρ (κ h : ℝ) (u : ℝ → ℝ) := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2
      ∂((volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziHamiltonian κ h (fun _ => u) p.1 p.2 x) ∂P
    let q (κ h : ℝ) (u : ℝ → ℝ) := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ k, (∫ x, x k
      ∂((volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziHamiltonian κ h (fun _ => u) p.1 p.2 x)) ^ 2 ∂P
    ρ 1 h' u' = κ * ρ κ h u ∧ q 1 h' u' = κ * q κ h u ∧
      ∀ α : ℝ,
        shcherbinaTirozziR u' α (q 1 h' u') (Real.sqrt (ρ 1 h' u' - q 1 h' u')) =
          shcherbinaTirozziR u α (q κ h u) (Real.sqrt (ρ κ h u - q κ h u)) / κ ∧
        shcherbinaTirozziRBar u' α (q 1 h' u') (Real.sqrt (ρ 1 h' u' - q 1 h' u')) =
          shcherbinaTirozziRBar u α (q κ h u) (Real.sqrt (ρ κ h u - q κ h u)) / κ := by
  intro L D' u' h'
  have hκpos := hκ₀.trans_le hκ
  set a := Real.sqrt κ with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 hκpos
  have ha2 : a ^ 2 = κ := Real.sq_sqrt hκpos.le
  have hL1 : 1 ≤ L := le_max_left _ _
  have haL : a⁻¹ ≤ L := by
    refine (inv_anti₀ (Real.sqrt_pos.2 hκ₀) (Real.sqrt_le_sqrt hκ)).trans ?_
    rcases le_total 1 κ₀ with h1 | h1
    · exact (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 h1)).trans hL1
    · refine (inv_anti₀ hκ₀ ?_).trans (le_max_right _ _)
      exact (Real.le_sqrt hκ₀.le hκ₀.le).2 (by nlinarith)
  have hu' : u' = fun y => u (a⁻¹ * y) := funext fun y => by
    simp only [u', div_eq_inv_mul]
    rfl
  have hDD' : D ≤ D' := (le_abs_self D).trans
    (le_mul_of_one_le_right (abs_nonneg D) (one_le_pow₀ hL1))
  have hiter (j : ℕ) : iteratedDeriv j u' =
      fun y => a⁻¹ ^ j * iteratedDeriv j u (a⁻¹ * y) := by
    rw [hu', TauCeti.iteratedDeriv_comp_mul_left]
    rfl
  refine ⟨⟨?_, ?_, fun x => hu0 _, ?_, fun j hj => ?_, fun j h1 hj x => ?_⟩, ?_⟩
  · have h₀0 : 0 ≤ h₀ := (abs_nonneg h).trans hh
    dsimp only [h']
    rw [abs_div, abs_of_pos ha0, div_eq_mul_inv]
    exact mul_le_mul hh haL (inv_nonneg.2 ha0.le) h₀0
  · have h := hconc.comp_linearMap (a⁻¹ • LinearMap.id (R := ℝ) (M := ℝ))
    rw [Set.preimage_univ] at h
    rw [hu']
    exact h
  · simp only [u', zero_div]
    exact (neg_le_neg hDD').trans huD
  · rw [hiter]
    exact ((hud j hj).comp (differentiable_id.const_mul a⁻¹)).const_mul _
  · rw [hiter]
    dsimp only
    rw [abs_mul, abs_pow, abs_of_pos (inv_pos.2 ha0)]
    have hpow : a⁻¹ ^ j ≤ L ^ 4 :=
      (pow_le_pow_left₀ (inv_nonneg.2 ha0.le) haL j).trans (pow_le_pow_right₀ hL1 hj)
    refine (mul_le_mul hpow ((huDk j h1 hj _).trans (le_abs_self D)) (abs_nonneg _)
      (pow_nonneg (zero_le_one.trans hL1) 4)).trans_eq ?_
    exact mul_comm _ _
  intro P ρ q
  have hoverlap := shcherbinaTirozzi_overlaps_confinement_one (N := N + 1) (M := M) (κ := κ)
    (h := h) (u := fun _ => u) hκpos P
  obtain ⟨hρ, hq⟩ :
      ρ 1 h' u' = κ * ρ κ h u ∧ q 1 h' u' = κ * q κ h u := by
    simpa only [Nat.cast_add, Nat.cast_one] using hoverlap
  refine ⟨hρ, hq, fun α => ?_⟩
  have hc : Real.sqrt (ρ 1 h' u' - q 1 h' u') = a * Real.sqrt (ρ κ h u - q κ h u) := by
    rw [hρ, hq, ← mul_sub, Real.sqrt_mul hκpos.le]
  rw [hc, hq, ← ha2, hu']
  have h1 := shcherbinaTirozziR_comp_inv_mul u α (q κ h u) (Real.sqrt (ρ κ h u - q κ h u))
    ha0.ne'
  have h2 := shcherbinaTirozziRBar_comp_inv_mul u α (q κ h u)
    (Real.sqrt (ρ κ h u - q κ h u)) ha0.ne'
  rw [inv_pow] at h1 h2
  rw [ha2] at h1 h2 ⊢
  exact ⟨h1.trans (inv_mul_eq_div _ _), h2.trans (inv_mul_eq_div _ _)⟩

/-- **Talagrand, Theorem 3.2.14, Eq. (3.118).** Along the cavity path at the replica-symmetric
parameters, the product of the last spins of two replicas (equal or distinct) changes by at
most `K/(N+1)` between `t = 0` and `t = 1`, where `K` depends only on the replica index set and
on `κ₀, h₀, D`. -/
theorem exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div
    (R : Type) [Fintype R] [LinearOrder R] (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : ℝ → ℝ) (b : Fin 2 → R),
      κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      let P_full := (Measure.pi fun _ : Fin M =>
        Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      let G_full (p : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziHamiltonian κ h (fun _ => u) p.1 p.2 x
      let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
      let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ k, (∫ x, x k ∂(G_full p)) ^ 2 ∂P_full
      let r := shcherbinaTirozziR u (M / (N + 1)) q (Real.sqrt (ρ - q))
      let rBar := shcherbinaTirozziRBar u (M / (N + 1)) q (Real.sqrt (ρ - q))
      let Gc (s : ℝ) (d : CavDis[N, M]) := (volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar s d.1 (fun _ => u) d.2.1 d.2.2 x
      let law := cavLaw[N, M, r.toNNReal]
      |(∫ d, ∫ σ : R → ℝ^(N + 1), σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
            ∂(Measure.pi fun _ : R => Gc 1 d) ∂law) -
        ∫ d, ∫ σ : R → ℝ^(N + 1), σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
            ∂(Measure.pi fun _ : R => Gc 0 d) ∂law| ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨K, hK, hone⟩ := exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div_of_le R
    1 1 (h₀ * max 1 κ₀⁻¹) (|D| * max 1 κ₀⁻¹ ^ 4) one_pos
  refine ⟨K / κ₀, div_nonneg hK hκ₀.le, ?_⟩
  intro N M κ h u b hκ hh hM hconc hu0 huD hud huDk P_full G_full ρ q r rBar Gc law
  have hκpos := hκ₀.trans_le hκ
  obtain ⟨⟨hh', hconc', hu0', huD', hud', huDk'⟩, -, -, hparam⟩ :=
    shcherbinaTirozzi_confinement_one_data (N := N) (M := M) hκ₀ hκ hh hconc hu0 huD hud huDk
  have hinc := hone N M 1 (h / Real.sqrt κ) (fun y => u (y / Real.sqrt κ)) b le_rfl le_rfl hh'
    hM hconc' hu0' huD' hud' huDk'
  obtain ⟨hr', hrBar'⟩ := hparam ((M : ℝ) / ((N : ℝ) + 1))
  change _ = r / κ at hr'
  change _ = rBar / κ at hrBar'
  dsimp only at hinc
  rw [hr', hrBar'] at hinc
  have hnn : (r / κ).toNNReal = r.toNNReal / ⟨κ, hκpos.le⟩ := by
    rw [Real.toNNReal_div' hκpos.le]
    congr 1
    exact Real.toNNReal_of_nonneg hκpos.le
  rw [hnn] at hinc
  have hscale (t : ℝ) :=
    integral_integral_pi_shcherbinaTirozziCavityGibbs_confinement_one (N := N) (M := M) (h := h)
      (rBar := rBar) (t := t) hκpos r.toNNReal (u := fun _ => u) P_full
      (fun σ : R → ℝ^(N + 1) => σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)) (fun σ => by
        simp only [PiLp.smul_apply, smul_eq_mul]
        rw [mul_mul_mul_comm, Real.mul_self_sqrt hκpos.le])
  -- from the rescaled increment to the original one
  have hfinal {A B A' B' : ℝ} (hA : A' = κ * A) (hB : B' = κ * B)
      (h : |A' - B'| ≤ K / ((N : ℝ) + 1)) : |A - B| ≤ K / κ₀ / ((N : ℝ) + 1) := by
    rw [hA, hB, ← mul_sub, abs_mul, abs_of_pos hκpos] at h
    rw [div_right_comm, le_div_iff₀ hκ₀, mul_comm]
    exact (mul_le_mul_of_nonneg_right hκ (abs_nonneg _)).trans h
  exact hfinal (hscale 1) (hscale 0) hinc

/-- **The replica-symmetric equations with accuracy `K/(N+1)`** (the consequence of Talagrand,
Theorem 3.2.14): the quenched overlaps satisfy Eqs. (3.69), (3.76), (3.77) up to `K/(N+1)`. -/
theorem exists_shcherbinaTirozzi_rsEquations_accuracy_div (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      let P_full := (Measure.pi fun _ : Fin M =>
        Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      let G_full (p : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziHamiltonian κ h (fun _ => u) p.1 p.2 x
      let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
      let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ k, (∫ x, x k ∂(G_full p)) ^ 2 ∂P_full
      let r := shcherbinaTirozziR u (M / (N + 1)) q (Real.sqrt (ρ - q))
      let rBar := shcherbinaTirozziRBar u (M / (N + 1)) q (Real.sqrt (ρ - q))
      let a : ℝ := 2 * κ + r - rBar
      0 < a ∧ |ρ - (a⁻¹ + (r + h ^ 2) / a ^ 2)| ≤ K / ((N : ℝ) + 1) ∧
        |q - (r + h ^ 2) / a ^ 2| ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨K₁, hK₁, h₁⟩ :=
    exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div (Fin 1) κ₀ h₀ D hκ₀
  obtain ⟨K₂, hK₂, h₂⟩ :=
    exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div (Fin 2) κ₀ h₀ D hκ₀
  set K : ℝ := max K₁ K₂ with hK
  have hK0 : 0 ≤ K := hK₁.trans (le_max_left _ _)
  refine ⟨K, hK0, ?_⟩
  intro N M κ h u hκ hh hM hconc hu0 huD hud huDk P_full G_full ρ q r rBar a
  have hκpos := hκ₀.trans_le hκ
  have hn : 0 < (N : ℝ) + 1 := by positivity
  obtain ⟨⟨hu1, hu2, -⟩, hD1, hD2, -⟩ :=
    differentiable_and_norm_deriv_le_of_iteratedDeriv_four hud huDk
  refine abs_sub_rsEquations_le_of_cavity_increment_le (N := N) (M := M) (κ := κ) (h := h)
    (D := D) (D₂ := D) (ε := K / ((N : ℝ) + 1)) hκpos hM hconc hu0 hu1 hu2 hD1 hD2
    (div_nonneg hK0 hn.le) fun _ _ _ => ?_
  have hA := h₁ N M κ h u ![0, 0] hκ hh hM hconc hu0 huD hud huDk
  have hB := h₂ N M κ h u ![0, 1] hκ hh hM hconc hu0 huD hud huDk
  refine ⟨?_, hB.trans (div_le_div_of_nonneg_right (le_max_right _ _) hn.le)⟩
  obtain ⟨hr0, -, hrr, -⟩ := shcherbinaTirozzi_rsParameters_bounds hconc hu1 hu2 hD1 hD2
    (show (0 : ℝ) ≤ M / (N + 1) by positivity) q (Real.sqrt (ρ - q))
  change 0 ≤ r at hr0
  change rBar ≤ r at hrr
  have hlast : Measurable fun x : ℝ^(N + 1) => x (Fin.last N) := by
    fun_prop
  let Gc (s : ℝ) (d : CavDis[N, M]) := (volume : Measure (ℝ^(N + 1))).tilted fun x =>
    -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar s d.1 (fun _ => u) d.2.1 d.2.2 x
  -- the second moment of one last spin read as a one replica average
  have hsq (s : ℝ) (hs : s ≤ 1) :
      (∫ d, ∫ x : ℝ^(N + 1), x (Fin.last N) ^ 2 ∂(Gc s d) ∂cavLaw[N, M, r.toNNReal]) =
        ∫ d, ∫ σ : Fin 1 → ℝ^(N + 1), (σ 0) (Fin.last N) * (σ 0) (Fin.last N)
          ∂(Measure.pi fun _ : Fin 1 => Gc s d) ∂cavLaw[N, M, r.toNNReal] := by
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    have : IsProbabilityMeasure (Gc s d) :=
      isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκpos
        (by rwa [Real.coe_toNNReal r hr0]) hs (fun _ => hu1.continuous.measurable) (fun _ => hu0)
          d.2.1 d.2.2
    simp only [← sq]
    exact (integral_pi_eval (Gc s d) (0 : Fin 1) (fun x : ℝ^(N + 1) => x (Fin.last N) ^ 2)
      (hlast.pow_const 2).aestronglyMeasurable).symm
  change |(∫ d, ∫ x : ℝ^(N + 1), x (Fin.last N) ^ 2 ∂(Gc 1 d) ∂cavLaw[N, M, r.toNNReal]) -
    ∫ d, ∫ x : ℝ^(N + 1), x (Fin.last N) ^ 2 ∂(Gc 0 d) ∂cavLaw[N, M, r.toNNReal]| ≤ _
  rw [hsq 1 le_rfl, hsq 0 zero_le_one]
  exact hA.trans (div_le_div_of_nonneg_right (le_max_left _ _) hn.le)

end SpinGlasses
